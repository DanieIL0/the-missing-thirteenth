// Twelve little couriers. All pieces are in mould coordinates, with the
// centre seam at x=100 and the soles at y=256.
const figure = (() => {
  let serial = 0;
  // First visible row, vinyl, trim, jacket, neckerchief.
  const cast = [
    [0,  'fff3de','ff9689','2351ba','f04424'],
    [34, 'bc7148','743728','e34528','ffcf60'],
    [39, '95c85e','477445','ffe18a','f06942'],
    [21, '9185bc','ffc7bd','313677','ffaf45'],
    [39, 'fff5df','cc8994','f58ea9','944162'],
    [42, 'eed3ac','69392b','218a91','ffb932'],
    [18, 'ef7338','673321','304e80','a8d7da'],
    [35, '294e73','ff9c36','298abb','f04a27'],
    [9,  'cf8757','713a28','447460','f3c158'],
    [35, 'fff8e9','353343','e85226','ffe298'],
    [17, '595084','c088bd','352758','f88b48'],
    [50, 'ffbfbd','ef5681','3b83ae','ffe89c']
  ];
  return function figure(i,foil=false) {
    const [top,body,trim,suit,scarf] = cast[i];
    const id = 'courier'+(++serial)+'-';
    let defs = '';
    const fill = key => 'url(#'+id+key+')';
    const path = (d,k,attrs='') => `<path d="${d}" fill="${fill(k)}" ${attrs}/>`;
    const oval = (x,y,a,b,k,r=0) => `<ellipse cx="${x}" cy="${y}" rx="${a}" ry="${b}" fill="${fill(k)}" transform="rotate(${r} ${x} ${y})"/>`;
    const pair = s => s+'<g transform="translate(200 0) scale(-1 1)">'+s+'</g>';
    const line = (d,w,c,opacity=1) => `<path d="${d}" fill="none" stroke="${c}" stroke-width="${w}" opacity="${opacity}" stroke-linecap="round" stroke-linejoin="round"/>`;
    const tint = (hex,t) => '#'+hex.match(/../g).map(h=>Math.round(parseInt(h,16)*(1-Math.abs(t))+255*Math.max(0,t)).toString(16).padStart(2,'0')).join('');
    function gradient(key,stops,params='cx="35%" cy="24%" r="82%"',type='radialGradient') {
      defs += `<${type} id="${id+key}" ${params}>`+stops.map(([offset,c,a=1])=>`<stop offset="${offset}%" stop-color="${c}" stop-opacity="${a}"/>`).join('')+`</${type}>`;
    }
    function mould(k,c,gold='ffbc33') {
      const t = n=>tint(foil?gold:c,n);
      gradient(k,foil ?
        [[0,t(.94)],[10,t(.69)],[22,t(.15)],[39,t(-.09)],[52,t(.34)],[56,t(.61)],[60,t(.27)],[68,t(-.24)],[76,t(-.54)],[84,t(-.27)],[94,t(.31)],[100,t(-.36)]] :
        [[0,t(.41)],[22,t(.16)],[48,t(0)],[69,t(-.10)],[83,t(-.27)],[92,t(-.14)],[100,t(-.31)]]);
    }
    mould('shell',body);
    mould('trim',trim,'ba7016');
    mould('suit',suit,'d48a1b');
    mould('silk',scarf,'ffe489');
    mould('milk','fff1d9','ffe899');
    mould('peach','ff9785','e58e29');
    mould('boot',i===7?trim:body,'edaa24');
    mould('button','ffcc51','ffcc51');
    gradient('eye',[[0,'#56433c'],[29,'#271c21'],[68,'#140f18'],[90,'#38262a'],[100,'#140e13']]);
    gradient('shade',[[0,'#270e1b',.52],[64,'#270e1b',.32],[100,'#270e1b',0]],'r="50%"');
    gradient('light',[[0,'white',.8],[100,'white',0]],'r="50%"');
    gradient('glint',[[0,'white'],[100,'#fffce6']]);
    gradient('pink',[[0,foil?'#ff7800':'#ff674d',.67],[100,'#f7584a',0]],'r="50%"');
    const ink='#2b181c';
    const gleam=(x,y,w,h,r)=>oval(x,y,w,h,'light',r)+oval(x,y,w*.44,h*.28,'glint',r);

    // Boots, body, mitten cuffs and moulded jacket.
    let toy = pair(oval(76,231,22,22,'suit')+
      oval(72,242,24,14,'boot',-6)+oval(68,238,14,5,'light',-12));
    toy += pair(oval(51,201,16,27,'suit',26)+oval(41,217,13,14,'boot',20)+
      oval(46,213,7,6,'boot')+oval(46,207,15,6,'suit',25));
    toy += path('M62 181Q100 162 138 181C150 216 153 235 127 237Q100 240 73 237C47 235 50 214 62 181Z','suit');
    toy += line('M100 203V235',2,'#301933',.27)+line('M103 206V234',1.6,'white',.28);
    for (const y of [213,227]) toy+=oval(100,y+1,7,6,'shade')+oval(100,y,4.3,4.3,'button');
    toy += oval(100,190,56,26,'shade')+
      path('M127 194Q152 177 166 188L159 195L165 203Q143 209 127 194','silk')+
      path('M62 182Q98 191 138 181L143 193Q105 211 58 193Z','silk')+
      oval(135,194,11,10,'silk')+oval(100,183,64,17,'shade');

    // Cast the ears behind the head. Small asymmetries keep the long ears
    // and stems from looking like mirrored graphics.
    const ear = (x,y,w,h,r,k='shell',inside='trim') =>
      `<g transform="translate(${x} ${y}) rotate(${r})">`+
        oval(0,0,w,h,k)+oval(0,h*.09,w*.67,h*.74,'shade')+
        oval(0,h*.11,w*.53,h*.64,inside)+oval(-w*.52,-h*.59,w*.35,h*.25,'light',28)+'</g>';
    const points = path('M24 103C14 78 13 27 24 26Q39 21 77 70Z','shell')+
      path('M32 89Q23 57 30 40Q44 44 63 73Z','trim');
    switch(i) {
      case 0: toy+=ear(67,53,21,50,-11)+ear(135,57,21,48,18); break;
      case 1: case 9: toy+=pair(ear(41,67,29,29,-21,i===9?'trim':'shell',i===9?'shell':'trim')); break;
      case 2: toy+=pair(oval(57,73,31,31,'shell')); break;
      case 3: case 6: case 10: toy+=pair(points); break;
      case 4: toy+=pair(ear(28,113,18,31,37,'milk','trim')); break;
      case 5: toy+=pair(oval(27,111,21,49,'trim',12)); break;
      case 7: toy+=path('M83 69Q66 30 91 43L109 59Q134 32 132 51L117 73Z','shell');break;
      case 8: toy+=pair(line('M75 76Q49 51 57 21M54 43Q36 43 33 30',15,'#'+(foil?'b07222':trim))+
        line('M68 64Q49 41 56 19M51 41Q36 39 32 28',4,'white',.34)+ear(31,77,19,30,-49));break;
      case 11: toy+=pair(oval(30,85,13,29,'trim',-42)+oval(26,117,16,24,'trim',-74)+oval(30,144,13,24,'trim',61));break;
    }
    if(i===4) for(let j=0;j<12;j++) {
      const a=j*Math.PI/6;
      toy+=oval(100+69*Math.cos(a),125+58*Math.sin(a),22,23,'shell');
    }
    const head='M19 127C21 81 54 57 100 57S179 81 181 127C189 177 150 192 100 192S11 177 19 127Z';
    toy+=path(head,'shell');
    if(i===0 || i===1 || i===3 || i===9) toy+=oval(65,81,32,11,'light',-25);
    if(i===2) toy+=pair(oval(57,76,23,24,'milk'));
    if(i===3) toy+=pair(line('M28 128L41 131M27 141L39 141',6,ink,.4))+
      line('M87 69L90 81M100 67V86M113 69L110 81',6,ink,.32);
    if(i===4) toy+=oval(100,131,69,56,'trim')+oval(67,87,27,18,'shell',-22)+oval(128,86,26,17,'shell',20)+oval(98,78,25,20,'shell');
    if(i===5 || i===9) {
      const patch=oval(65,128,24,29,'trim',31);
      toy+=i===9?pair(patch):patch;
    }
    if(i===6) toy+=path('M23 137Q54 118 100 151Q146 118 177 137C173 203 27 203 23 137','milk')+
      pair(path('M21 69Q17 33 24 27Q32 22 53 44Q32 42 21 69','trim'));
    if(i===7 || i===10) toy+=path('M100 110C46 56 4 158 62 180Q100 194 138 180C196 158 154 56 100 110','milk');
    if(i===8) toy+=pair(oval(49,109,5,4,'milk')+oval(63,97,5,4,'milk')+oval(79,106,5,4,'milk'));
    if(i===11) toy+=pair(oval(76,99,4,4,'trim')+oval(89,93,3,3,'trim'));

    // Glass insets and pad-printed expressions.
    const y=i===2?76:132, x=i===2?57:65;
    const eye=oval(x,y+1,12,14,'shade')+oval(x,y,8.6,10,'eye')+
      oval(x-2.5,y-4,2.8,2.6,'glint')+oval(x+3,y+4,2,1.6,'light');
    toy+=pair(oval(49,151,20,12,'pink')+oval(47,149,4,1.6,'light',-15));
    toy+=i===3?eye+line('M127 134Q135 124 143 134',4,ink):pair(eye);
    if([1,4,5,8,9].includes(i)) toy+=oval(100,151,26,20,'shade')+oval(100,149,24,19,'milk');
    if(i===2 || i===11) {
      toy+=line(i===2?'M62 137Q100 157 138 137':'M82 140Q100 156 118 140',4,ink);
      if(i===2) toy+=pair(oval(93,126,2.5,3,'eye'));
    } else if(i===7) toy+=path('M85 142Q100 124 115 142Q100 161 85 142','trim');
    else {
      if(i===10) toy+=pair(path('M86 151L93 153L89 162Z','glint'));
      toy+=line('M100 143V150M89 152Q95 157 100 150Q106 157 111 152',3.3,ink);
      toy+=path('M91 140C91 134 109 134 109 140Q100 154 91 140Z',i===0?'peach':'eye');
      toy+=oval(97,139,3,1.4,'light');
    }
    if(foil) toy+=gleam(54,85,16,5,-33)+gleam(169,115,4,12,-14)+
      path('M144 77Q145 90 156 91Q145 93 144 105Q142 93 132 91Q142 89 144 77Z','glint');
    return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 ${top} 200 ${260-top}" aria-hidden="true"><defs>${defs}</defs>${toy}</svg>`;
  };
})();
