'use strict';

const $ = id => document.getElementById(id);
const main = $('main');
const sources = JSON.parse($('sources').textContent);
const count = Object.values(sources).join('\n').match(/^(lemma|theorem|corollary) /gm).length;
const names=['Pip','Kite','Moss','Moon','Wool','Bay','Ember','Blue','Olive','Tip','Dusk','Fin'];
const closeNotes=()=>$('notes').close();
$('close').onclick=closeNotes;
$('notes').onclick=e=>{if(e.target===$('notes') && (e.clientX<$('notes').getBoundingClientRect().left || e.clientX>$('notes').getBoundingClientRect().right))closeNotes();};
function notes(title,body){
  $('noteBody').innerHTML=`<h2 id="notesName">${title}</h2>${body}`;
  $('notes').showModal();
}
function heading(label,title,lead){
  return `<div class="heading"><h1>${title}</h1><p>${lead}</p></div>`;
}
const star='<svg viewBox="0 0 32 40" aria-hidden="true"><path d="M16 0Q17 18 32 20Q17 21 16 40Q15 21 0 20Q15 18 16 0" fill="currentColor"/></svg>';
function product(b){
  return `<span class="product ${b?'blue':'red'}" aria-hidden="true">
    <span class="stock">${parcel(b)}</span>
    <span class="model">${figure(b?1:0,b)}</span>
    ${b?`<span class="glow">${star}${star}</span>`:''}
    </span>`;
}

// Counts are integers. Only the presentation rounds ratios to percentages.
const total=12n**12n, allPlain=11n**12n;
let factorial=1n;
for(let k=2n;k<=12n;k++)factorial*=k;
const tasks=[
  {name:'Full set',a:factorial,b:total-allPlain-1n,title:'B is <em>12,061.9×</em> as likely.',
   short:'One repeat ruins A. With B, one case of each kind is enough.',
   why:'A has to pull all 12 different foils in 12 tries. B needs any mix of regular and all-foil cases.',
   math:'A wins on 12! permutations. B wins on 12¹² − 11¹² − 1 histories. An all-foil run misses every regular.',
   link:'#proofs/The_Missing_Thirteenth/twelve_thousand_fold'},
  {name:'One favourite foil',a:total-allPlain,b:total-allPlain,title:'It’s <em>a tie.</em>',
   short:'Your favourite has a 1 in 12 chance of being foil in either case.',
   why:'Pick one character. In A, one of 12 tickets makes that character foil. In B, the jackpot ticket does the same.',
   math:'Both miss your favourite on 11¹² histories. This tie holds at any budget.',
   link:'#proofs/Foil_Paradox/favourite_tie'},
  {name:'Any foil',a:total,b:total-allPlain,title:'A wins <em>immediately.</em>',
   short:'A guarantees a foil. B can still miss twelve times in a row.',
   why:'Even after 12 cases, B has about a 35% chance of giving you no foils.',
   math:'A has zero losing histories. B loses on 11¹² histories because each case has 11 regular tickets.',
   link:'#proofs/Foil_Paradox/first_foil'}
];
const commas=x=>x.toLocaleString('en-US');
function pct(x){
  const p=100*Number(x)/Number(total);
  return (p===100?'100':p.toFixed(p<1?5:2))+'%';
}
let pick='',goal=0;
function rules(){
  notes('What’s in a case?',`<p>Each case holds all 12 characters, one of each. Every character has a regular and a gold foil version.</p>
  <div class="cast">${names.map((name,i)=>`<div>${figure(i)}<small>${name}</small></div>`).join('')}</div>
  <p><b>A</b> turns one uniformly random character into a foil. <b>B</b> turns all 12 into foils with probability 1/12. Otherwise B has 12 regulars.</p>
  <p>Choose one factory for all 12 cases. Equal prices, independent draws, no trading.</p>`);
}
function foilPage(){
  if(pick){results();return;}
  main.innerHTML=`<div class="foil">
    ${heading('','Which case would you <em>pick?</em>','12 cases. 12 characters per case. Collect all 24 versions.')}
    <div class="duel">
      <button class="choice" data-vote="A" aria-label="Pick A, one guaranteed foil">${product(false)}
       <span class="option"><b>A</b>One guaranteed</span><span class="terms">1 random foil in every case</span></button>
      <button class="choice" data-vote="B" aria-label="Pick B, all or nothing">${product(true)}
       <span class="option"><b>B</b>All or nothing</span><span class="terms">1 in 12 chance of all 12 foils</span></button>
      <button class="tie" data-vote="tie" aria-label="Predict a tie">Tie</button>
    </div>
    <div class="tools"><button class="text" id="openRules">See the 12 characters</button>
      <span>Regular + foil</span><button class="text" id="showOdds">Reveal odds <i>→</i></button>
    </div></div>`;
  $('openRules').onclick=rules;
  main.querySelectorAll('[data-vote]').forEach(b=>b.onclick=()=>vote(b.dataset.vote));
  $('showOdds').onclick=()=>vote('none');
}
function vote(x){pick=x;goal=0;results();main.focus({preventScroll:true});window.scrollTo(0,0);}
function results(){
  const g=tasks[goal];
  main.innerHTML=`<div class="foil result">
    <div class="switches" aria-label="Collection goal">${tasks.map((t,i)=>`<button aria-pressed="${i===goal}" data-goal="${i}">${t.name}</button>`).join('')}</div>
    <div aria-live="polite">${heading('',g.title,g.short)}</div>
    <div class="duel">${['A','B'].map((key,i)=>`<div class="stat">
      ${product(!!i)}<span class="digits">${pct(i?g.b:g.a)}</span>
      <span class="terms">${key} · ${i?'All or nothing':'One guaranteed'}${pick===key?' · Your pick':''}</span>
      </div>`).join('')}</div>
    <div class="tools"><button class="text" id="reset">← Start over</button>
      <button id="explain" class="text">${pick==='tie'?'You picked a tie · ':''}See the maths</button>
      <a class="text" href="${g.link}">Isabelle proof ↗</a>
    </div></div>`;
  main.querySelectorAll('[data-goal]').forEach(b=>b.onclick=()=>{
    goal=+b.dataset.goal; results();main.querySelector(`[data-goal="${goal}"]`).focus({preventScroll:true});
  });
  $('reset').onclick=()=>{pick='';goal=0;foilPage();};
  $('explain').onclick=()=>notes(g.name,`<p>${g.why}</p><p>${g.math}</p>
    <table><caption>Winning histories out of ${commas(total)}</caption>
    <tr><th>A</th><td>${commas(g.a)}</td></tr><tr><th>B</th><td>${commas(g.b)}</td></tr></table>
    <p>Each case draws one of 12 equally likely tickets. There are 12¹² ordered histories.</p>
    <a class="text" href="${g.link}">Read the proof ↗</a>`);
}
function lastPage(){
  main.innerHTML=`<div class="experiment">
    ${heading('','Stay or <em>switch?</em>','One secret replaces a regular in 1 out of 12 cases.')}
    <div class="bench"><div class="counter"><div class="boxes" id="boxes" aria-hidden="true"></div>
      <label for="seen" id="seenLabel"></label><input type="range" min="0" max="11" value="11" id="seen">
      <button id="chase" aria-pressed="false">Secret already pulled</button></div>
      <div class="reading" aria-live="polite"><span>Next box here</span><strong id="chance"></strong>
      <span>Fresh case &nbsp; 1 in 144</span><h2 id="choice"></h2></div></div>
    <div class="tools"><button class="text" id="clear">Reset</button>
      <button class="text" id="why">Why these odds?</button><a class="text" href="#proofs/The_Missing_Thirteenth/last_box">Isabelle proof ↗</a></div>
    </div>`;
  let secret=false;
  function paint(){
    const s=+$('seen').value;
    $('seenLabel').textContent=`${s} watched · ${12-s} left`;
    $('boxes').innerHTML=names.map((_,i)=>`<div class="slot">${i<s?figure(i,secret&&i===0):'<span>?</span>'}</div>`).join('');
    $('chance').textContent=secret?'0%':'1 in '+(144-s);
    $('choice').textContent=secret?'Switch.':s?'Stay.':'Either.';
    $('chase').setAttribute('aria-pressed',String(secret));
  }
  $('chase').onclick=()=>{secret=!secret;$('seen').min=secret?'1':'0';if(secret&&+$('seen').value===0)$('seen').value=1;paint();};
  $('seen').oninput=paint;
  $('clear').onclick=()=>{secret=false;$('seen').min='0';$('seen').value=0;paint();};
  $('why').onclick=()=>notes('Count the tickets.',`<p>Of 144 tickets, 132 give no secret. Each remaining ticket puts the secret in a different slot.</p>
    <p>${secret?'Someone pulled the only possible secret. Every box left is regular.':`You saw ${$('seen').value} ordinary pulls, leaving ${144-Number($('seen').value)} possible tickets. Only one puts a secret in the next slot.`}</p>
    <p>Only count pulls you saw. An empty slot alone tells you nothing.</p><a class="text" href="#proofs/Open_Case/one_winning_ticket">One winning ticket ↗</a>`);
  paint();
}

// Enumerate all 169 seeds to show the pair projection the auditor sees.
// This is a small visual check. Pairwise_Trap proves the general odd-size result.
function auditSeeds(offset,pair){
  const cells=Array.from({length:169},()=>({count:0,fail:0}));
  const [x,y]=[[0,1],[0,2],[1,2]][pair];
  for(let i=0;i<13;i++) for(let j=0;j<13;j++){
    const gaps=[i,(i+j)%13,(i+2*j+offset)%13];
    const cell=cells[13*gaps[x]+gaps[y]];
    cell.count++;
    if(gaps[0]===gaps[1]&&gaps[1]===gaps[2]) cell.fail++;
  }
  return cells;
}


function auditPage(){
  main.innerHTML=`<div class="experiment">
    ${heading('','Every pair passes. <em>Enough?</em>','Three cases. Each omits one of 13 designs. You want all 13.')}
    <div class="bench"><div class="matrix">
      <div class="switches" id="pairs" aria-label="Cases to inspect">${['1 + 2','1 + 3','2 + 3'].map((s,i)=>`<button data-pair="${i}">${s}</button>`).join('')}</div>
      <div class="auditgrid" id="grid" role="img" aria-label="Omission pairs"></div>
      <span id="key"></span></div>
      <div class="reading"><div class="switches"><button id="zero">Offset 0</button><button id="one">Offset 1</button></div>
      <div id="summary" aria-live="polite"></div>
      <button class="solid" id="show"></button></div>
    </div>
    <div class="tools"><button id="explanation" class="text">How to read the grid</button>
      <a class="text" href="#proofs/The_Missing_Thirteenth/audit_blind_spot">Isabelle proof ↗</a></div></div>`;
  let offset=0,pair=0,show=false;
  function paint(){
    const cells=auditSeeds(offset,pair);
    const fail=cells.reduce((s,x)=>s+x.fail,0);
    const passed=cells.filter(c=>c.count===1).length;
    $('pairs').querySelectorAll('button').forEach((b,i)=>b.setAttribute('aria-pressed',String(i===pair)));
    $('zero').setAttribute('aria-pressed',String(!offset));$('one').setAttribute('aria-pressed',String(!!offset));
    $('grid').innerHTML=cells.map((c,i)=>`<span class="${show&&c.fail?'bad':''}" title="Missing designs ${Math.floor(i/13)} and ${i%13}">${show&&c.fail?'×':c.count}</span>`).join('');
    $('grid').setAttribute('aria-label',`13 by 13 table. ${passed} pairs appear once.${show?' '+fail+' failures.':''}`);
    $('key').textContent=show?`${fail} failed collections out of 169`:'Every omission pair appears once.';
    $('show').textContent=show?'Back to pairs':'Reveal all three →';
    $('summary').innerHTML=show?`<span>Full set after three</span><strong>${((169-fail)*100/169).toFixed(2)}%</strong><span>Independent cases would give 99.41%.</span>`:
      `<span>Pairs matching the prediction</span><strong>${passed} / 169</strong><span>All pairwise checks pass.</span>`;
  }
  $('pairs').querySelectorAll('button').forEach((b,i)=>b.onclick=()=>{pair=i;paint();});
  $('zero').onclick=()=>{offset=0;paint();};$('one').onclick=()=>{offset=1;paint();};
  $('show').onclick=()=>{show=!show;paint();};
  $('explanation').onclick=()=>notes('What the audit misses',`<p>Choose two cases. Rows and columns represent the design each one omits. Every pair occurs once, exactly as with independent sampling.</p>
    <p>Choose a start <i>i</i> and a step <i>j</i> uniformly from 0 to 12. On a 13-position clock the omissions are <i>i</i>, <i>i + j</i> and <i>i + 2j + offset</i>.</p>
    <p>The collection fails only when all three omissions match. Try each offset with the results visible.</p>
    <a class="text" href="#proofs/Pairwise_Trap/all_pairs_pass">Why every pair passes ↗</a>`);
  paint();
}

const proofTitles={
  The_Missing_Thirteenth:'Exact numbers used in the demo',
  Foil_Paradox:'When guarantees hurt',
  Open_Case:'What a known opening tells you',
  Case_Model:'From tickets to histories',
  Ticket_Factory:'Secrets and replacement',
  Balanced_Cases:'The best independent packing rule',
  Linked_Cases:'The same odds can hide any success rate',
  Pairwise_Trap:'Every pair can look independent'
};
// Readability mode changes glyphs only. The source view preserves Isabelle escapes.
const symbols={open:'‹',close:'›',in:'∈',notin:'∉',le:'≤',ge:'≥',Rightarrow:'⇒',Longrightarrow:'⟹',And:'⋀',
  Sum:'∑',Union:'⋃',union:'∪',inter:'∩',times:'×',subseteq:'⊆',subset:'⊂',longleftrightarrow:'⟷',
  longrightarrow:'⟶',noteq:'≠',and:'∧',or:'∨',not:'¬',forall:'∀',exists:'∃',lambda:'λ',equiv:'≡'};
function proofsPage(name,target){
  if(!Object.hasOwn(sources,name)) name='The_Missing_Thirteenth';
  main.innerHTML=heading('','The proofs.',`${count} named results in ${Object.keys(sources).length} Isabelle/HOL theories.`)+
    `<div class="tags"><a href="#proofs/The_Missing_Thirteenth/twelve_thousand_fold">12,000× gap</a>
    <a href="#proofs/Foil_Paradox/strict_album_advantage">Every budget ≥ 2</a>
    <a href="#proofs/Foil_Paradox/jackpot_upper_bound">Optimality</a>
    <a href="#proofs/Open_Case/one_winning_ticket">Last slot</a>
    <a href="#proofs/Balanced_Cases/guaranteed_secret_penalty">Guaranteed secret</a>
    <a href="#proofs/Linked_Cases/any_rational_rate">Any success rate</a>
    <a href="#proofs/Pairwise_Trap/triple_loss_law">Pair audits</a></div>
    <h2>${proofTitles[name]}</h2>
    <section class="proof"><div class="row">
    <select id="file" aria-label="Theory file">${Object.keys(sources).map(n=>`<option value="${n}" ${n===name?'selected':''}>${n}.thy</option>`).join('')}</select>
    <button id="raw" class="smallbtn">Show raw source</button></div><pre tabindex="0" id="code" aria-label="Theory source"></pre></section>`;
  $('file').onchange=()=>{location.hash='proofs/'+$('file').value;};
  let raw=false;
  function renderCode(){
    const pre=$('code');pre.replaceChildren();
    const text=raw?sources[name]:sources[name].replace(/\\<(\w+)>/g,(s,k)=>symbols[k]||s);
    let marked,comment=false;
    for(const line of text.split('\n')){
      const node=document.createElement('span');
      node.textContent=line||' ';
      if(/^\s*(?:text |\\<open>|\(\*)/.test(line)) comment=true;
      if(comment)node.className='comment';
      if(/›|\\<close>|\*\)/.test(line))comment=false;
      if(target&&line.match(/^(?:lemma|theorem|corollary) (\w+)/)?.[1]===target){
        node.className='focus';marked=node;
      }
      pre.append(node);
    }
    if(marked)pre.scrollTop=marked.offsetTop-pre.offsetTop-45;
    $('raw').textContent=raw?'Show readable symbols':'Show raw source';
  }
  $('raw').onclick=()=>{raw=!raw;renderCode();};renderCode();
}
function route(){
  closeNotes();
  const [page,name,target]=(location.hash.slice(1)||'foil').split('/');
  const pages={foil:foilPage,last:lastPage,audit:auditPage,proofs:proofsPage};
  const key=Object.hasOwn(pages,page)?page:'foil';
  document.querySelectorAll('nav a').forEach(a=>{
    if(a.hash==='#'+key)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current');
  });
  pages[key](name,target);
  main.focus({preventScroll:true});
  window.scrollTo(0,0);
}
// Keyboard controls keep the presentation moving without a mouse.
window.addEventListener('keydown',e=>{
  if(e.altKey||e.metaKey||e.ctrlKey||e.repeat||$('notes').open||!main.querySelector('.foil'))return;
  const key=e.key.toLowerCase();
  if(!pick && ['a','b','t','='].includes(key)) vote(key==='a'?'A':key==='b'?'B':'tie');
  else if(!pick && key==='r') vote('none');
  else if(pick && key==='escape') $('reset').click();
  else if(pick && ['arrowright','arrowleft'].includes(key)){
    e.preventDefault();goal=(goal+(key==='arrowright'?1:2))%3;results();
  }
});
window.addEventListener('hashchange',route);
route();
