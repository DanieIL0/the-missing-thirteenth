// The cartons are drawn in three planes. The two print runs share a die line
// and a postage-stamp illustration, with different stock and spot inks.
const parcel = (() => {
  let serial = 0;
  return function parcel(blue=false){
    const id='post'+(++serial);
    const [ink,edge,shade,paper,accent]=blue?
      ['#2048b6','#153187','#0c1d59','#fff5ce','#f6bf46']:
      ['#ea432b','#b12113','#7c180f','#fff2d2','#ffbdac'];
    const front=blue?'matrix(1 -.076 0 1 72 42)':'matrix(1 .076 0 1 9 27)';
    const side=blue?'matrix(.79 .24 0 1 8 23)':'matrix(.79 -.24 0 1 202 42)';
    const flap=blue?'72 42 8 23 202 8 265 27':'9 27 71 8 265 23 202 42';
    const sideInk=blue?'#e0dcf8':'#ffe7ce';
    const seal=blue?
      '<circle cx="96" cy="132" r="66" fill="#85a2f5"/><path d="M46 88L55 108L74 113L55 120L48 140L41 120L23 113L41 106Z" fill="#fff7c8"/>':
      '<circle cx="96" cy="132" r="65" fill="#ffb592"/><circle cx="145" cy="110" r="16" fill="#ffed88"/>';
    const edges=Array.from({length:16},(_,i)=>`<path d="M${i*12} 0h7l-5 7h-7z" fill="${i%2?ink:blue?'#da3624':'#20459c'}"/>`).join('');
    const lines=Array.from({length:29},(_,i)=>`<rect x="${10+2.1*i}" y="176" width="${i%3===1?1.62:.86}" height="${i%5===0?23:20}" fill="${shade}"/>`).join('');
    const stamp = blue?
      `<circle cx="11" cy="19" r="13"/><circle cx="50" cy="19" r="13"/><rect x="3" y="11" width="55" height="43" rx="21"/>`:
      `<ellipse cx="17" cy="9" rx="7" ry="17" transform="rotate(-14 17 9)"/><ellipse cx="42" cy="9" rx="7" ry="17" transform="rotate(14 42 9)"/><rect x="3" y="15" width="54" height="39" rx="18"/>`;
    return `<svg viewBox="0 0 274 278" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">
    <defs>
      <linearGradient id="${id}side"><stop stop-color="${blue?edge:shade}"/><stop offset="1" stop-color="${blue?shade:edge}"/></linearGradient>
      <linearGradient id="${id}front" x1="0" x2="1" y1="0" y2="1">
      <stop stop-color="white" stop-opacity=".16"/><stop offset=".4" stop-color="white" stop-opacity="0"/><stop offset="1" stop-color="#341807" stop-opacity=".15"/></linearGradient>
      <linearGradient id="${id}foil" x1="0" x2="1" y1="1" y2="0"><stop stop-color="#df9e22"/><stop offset=".45" stop-color="#fffac1"/><stop offset=".57" stop-color="#f8cb50"/><stop offset="1" stop-color="#ffea87"/></linearGradient>
    </defs>
    <polygon points="${flap}" fill="${paper}" stroke="${edge}" stroke-width=".6"/>
    <g transform="${blue?'matrix(1 -.077 -.81 -.24 72 42)':'matrix(1 .077 .81 -.24 9 27)'}">
     <rect width="193" height="77" fill="${accent}"/><rect x="1" y="3" width="191" height="68" fill="${paper}"/>
     <path d="M0 73H193M16 0V73M177 0V73" fill="none" stroke="#341a0d" opacity=".22"/>
     <rect x="68" y="0" width="53" height="77" fill="${ink}"/>
     <path d="M74 19H114M74 29H114M74 39H114M74 49H114" stroke="${paper}" stroke-width="4"/>
    </g>
    <g transform="${side}">
      <rect width="81" height="224" fill="url(#${id}side)"/>
      <g fill="${sideInk}" font-family="Arial,sans-serif" text-anchor="middle">
        <text x="40" y="16" font-size="7" letter-spacing="1.2" font-weight="bold">SERIES 01</text>
        <path d="M8 22H73M8 128H73M8 154H73" stroke="${sideInk}" stroke-width=".65"/>
        ${Array.from({length:12},(_,i)=>`<g transform="translate(${15+23*(i%3)} ${38+24*Math.floor(i/3)})"><circle r="8.4" opacity=".82"/><path d="M-4 -5v-5M4 -5v-5" stroke="${sideInk}" stroke-width="3.2" stroke-linecap="round"/><circle cx="-3" cy="0" r="1.3" fill="${shade}"/><circle cx="3" cy="0" r="1.3" fill="${shade}"/></g>`).join('')}
        <text x="40" y="145" font-size="9" font-weight="bold">12 DESIGNS</text>
      </g>
      <rect x="6" y="171" height="39" width="69" fill="#f3e7cf"/>${lines}
      <text x="40" y="206" font-family="monospace" text-anchor="middle" font-size="6" fill="${shade}" letter-spacing=".6">0 1312 1224</text>
    </g>
    <g transform="${front}">
      <rect width="193" height="224" fill="${ink}"/>
      <rect width="193" height="7" fill="${paper}"/>${edges}
      <g fill="${paper}" text-anchor="middle">
        <text x="96" y="27" font-size="8.2" font-family="Arial,sans-serif" font-weight="bold" letter-spacing="3.2">SPECIAL DELIVERY</text>
        <text x="95" y="67" font-family="Georgia,serif" font-style="italic" font-weight="bold" font-size="44" letter-spacing="-3.5" stroke="${paper}" stroke-width="1.2" textLength="163" lengthAdjust="spacingAndGlyphs">Tiny Post</text>
      </g>
      <g transform="translate(0 5) scale(1 .96)">
        ${seal}
        <g transform="translate(63 95) scale(1.13)" fill="${paper}" stroke="${ink}" stroke-width="2.6">
          ${stamp}
          <g fill="${ink}" stroke="none"><circle cx="18" cy="34" r="2.5"/><circle cx="43" cy="34" r="2.5"/><ellipse cx="30.5" cy="38" rx="3.2" ry="2.4"/></g>
          <path d="M30 39v3m-5 0q3 3 5 0q3 3 6 0" stroke-width="1.5" stroke-linecap="round" fill="none"/>
        </g>
        <g transform="rotate(-7 97 163)" stroke="${ink}" stroke-width="2.2" fill="${paper}">
          <rect x="55" y="146" width="86" height="48" rx="3"/><path d="M56 193l42-31 42 31M55 146l43 29 43-29" stroke-linejoin="round"/>
          <path d="M98 164c-6-8-15 0 0 10 15-10 6-18 0-10" fill="${ink}"/>
        </g>
        <path d="M27 96q10 2 11 13q2-10 11-13q-10-1-11-13q-1 12-11 13M137 82q7 1 9 10q1-9 9-10q-8-2-9-10q-2 9-9 10" fill="${paper}"/>
        <g transform="translate(152 165) rotate(10)">
          <circle r="25" fill="url(#${id}foil)" stroke="${shade}" stroke-width=".65"/>
          <circle r="21.5" fill="none" stroke="${shade}" stroke-width="1" stroke-dasharray="1.5 1.5"/>
          <text text-anchor="middle" font-family="Georgia,serif" fill="${shade}" font-size="28" font-weight="bold" y="8">${blue?'B':'A'}</text>
        </g>
      </g>
      <path d="M10 201H183" stroke="${paper}" stroke-width=".7"/>
      <text x="12" y="215" fill="${paper}" font-family="Arial,sans-serif" font-size="8" font-weight="bold" letter-spacing=".95">12 VINYL FIGURES</text>
      <text x="181" y="215" fill="${paper}" font-family="Arial,sans-serif" font-size="8" text-anchor="end" font-weight="bold">VOL. 01</text>
      <rect width="193" height="224" fill="url(#${id}front)"/>
      <path d="M1 1h191v222" stroke="#fffbdf" stroke-width="1.3" fill="none" opacity=".35"/>
    </g></svg>`;
  };
})();
