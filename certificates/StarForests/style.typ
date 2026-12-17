#let ink = rgb("#151f32")
#let teal = rgb("#096160")
#let muted = rgb("#506071")
#let rule = rgb("#b6ceca")
#let body(title: "", number: "", running: "", field: "", source: "", written: "", proof: "", statement: "", content) = {
  set document(title: title, author: "Codex for Cameron-Lyons")
  set page(paper: "us-letter", margin: (x: 0.86in, top: 0.82in, bottom: 0.85in),
    header: context [
      #text(size: 9.3pt, weight: "bold", fill: teal, tracking: .5pt)[#upper(field)]
      #h(1fr)#text(size: 9.3pt,fill:muted)[#running #h(0.75em) · #h(0.75em) #number]
      #v(2pt)#line(length: 100%, stroke: rule + 0.65pt)
    ],
    footer: context [
      #line(length: 100%, stroke: rule + 0.65pt)
      #v(2pt)#text(size: 9.2pt,fill: muted)[Codex for Cameron-Lyons   #h(0.6em)·#h(0.6em)   #link(source)[Conjecture 6.1]#if proof != "" [ #h(0.6em) · #h(0.6em) #link("https://lefttosolve.com/r/"+proof)[Proof #proof]] else if written != "" [ #h(0.6em) · #h(0.6em) #link(written)[Written proof]] else [ #h(0.6em) · #h(0.6em) Research manuscript]#if statement != "" [ #h(0.6em) · #h(0.6em) #link("https://lefttosolve.com/r/"+statement)[Statement #statement]]]
      #h(1fr)#text(size:9.2pt,fill:teal)[#counter(page).display() / #counter(page).final().first()]
    ])
  set text(font: "Libertinus Serif", size: 12.45pt, fill: ink, lang: "en")
  set par(leading: 0.63em, spacing: 0.87em, justify: true)
  show link: set text(fill: teal)
  show math.equation.where(block: true): set block(above: 0.67em, below: 0.67em)
  show heading.where(level: 1): it => block(above: 8pt, below: 10pt,sticky:true)[#text(size:19.6pt, weight: "bold")[#it.body]]
  show heading.where(level: 2): it => block(above: 14pt, below: 9pt,sticky:true)[#text(size:14pt,fill:teal,weight:"bold")[#it.body]]
  content
}
#let result(it) = block(width:100%, fill:rgb("#eef6f5"), inset:(x:11pt,y:10pt), stroke:(left:teal+1.8pt),above:9pt,below:10pt,breakable:false, it)
