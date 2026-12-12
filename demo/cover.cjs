// Build the GitHub cover with exactly the same SVG paths as the interactive page.
const fs = require('node:fs');
const vm = require('node:vm');
const path = require('node:path');
const context = vm.createContext({});
for (const file of ['figures.js', 'parcels.js']) {
  vm.runInContext(fs.readFileSync(path.join(__dirname,file), 'utf8'),context);
}
function art(expr, x, y, width) {
  return vm.runInContext(expr,context).replace('<svg ', '<svg x="'+x+'" y="'+y+'" width="'+width+'" height="'+
    (width*(expr==='figure(0)'?260/200:expr==='figure(1,true)'?226/200:278/274))+'" ');
}
const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="520" viewBox="0 0 1280 520" role="img">
<title>Which case would you pick?</title>
<desc>Two Tiny Post cases, a regular rabbit and a gold foil bear. A always has one random foil. B has a one in twelve chance of all twelve foils.</desc>
<defs><radialGradient id="floor"><stop stop-color="#452612" stop-opacity=".38"/><stop offset="1" stop-color="#452612" stop-opacity="0"/></radialGradient></defs>
<rect width="1280" height="520" fill="#f8f5ec"/>
<g fill="#20201f" font-family="Georgia,serif" text-anchor="middle">
<text x="640" y="83" font-size="68" letter-spacing="-3">Which case would you <tspan fill="#c33623" font-style="italic">pick?</tspan></text>
<ellipse cx="342" cy="410" rx="248" ry="32" fill="url(#floor)"/><ellipse cx="938" cy="410" rx="248" ry="32" fill="url(#floor)"/>
<g text-anchor="start">${art('parcel(false)',130,121,293)}${art('parcel(true)',857,121,293)}</g>
${art('figure(0)',366,179,194)}${art('figure(1,true)',720,195,208)}
<text x="343" y="473" font-size="34" letter-spacing="-1">One guaranteed foil</text>
<text x="937" y="473" font-size="34" letter-spacing="-1">All or nothing</text>
</g></svg>`;
fs.writeFileSync(path.join(__dirname,'cover.svg'),svg+'\n');
