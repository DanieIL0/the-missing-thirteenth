"""Assemble the offline demo and include the current unmodified theory texts."""
import argparse
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ORDER = [
    "The_Missing_Thirteenth", "Foil_Paradox", "Open_Case", "Case_Model",
    "Ticket_Factory", "Balanced_Cases", "Linked_Cases", "Pairwise_Trap",
]


def assemble():
    theories = {name: (ROOT / (name + ".thy")).read_text(encoding="utf-8")
                for name in ORDER}
    if set(ORDER) != {p.stem for p in ROOT.glob("*.thy")}:
        raise SystemExit("Update the proof index to match the theory files")
    # The embedded JSON must never close the surrounding script element.
    data = json.dumps(theories, ensure_ascii=True).replace("<", r"\u003c")
    page = (HERE / "page.html").read_text(encoding="utf-8")
    app = "\n".join((HERE / file).read_text(encoding="utf-8")
                    for file in ("figures.js", "parcels.js", "app.js"))
    css = (HERE / "design.css").read_text(encoding="utf-8")
    for name, theorem in re.findall(r'#proofs/(\w+)/(\w+)', app):
        if not re.search(rf"^(?:lemma|theorem|corollary) {theorem}\b", theories[name], re.M):
            raise SystemExit(f"Unresolved proof link: {name}/{theorem}")
    return page.replace("/*STYLE*/", css).replace("PROOFS_JSON", data).replace("/*APP*/", app)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the committed demo for drift")
    args = parser.parse_args()
    output = ROOT / "index.html"
    content = assemble()
    if args.check:
        if output.read_text(encoding="utf-8") != content:
            raise SystemExit("Demo is out of date. Run python demo/build.py")
        print("All proof links and embedded sources match.")
    else:
        output.write_text(content, encoding="utf-8", newline="\n")
        print("Built index.html")
