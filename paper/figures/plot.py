"""Draw the six comparison intervals of Figure 1 from the LaTeX table.

The submitted graphic is already included. Regeneration requires ReportLab,
Latin Modern Type 1 fonts, and kpsewhich. It is independent of all verifiers.
"""
from pathlib import Path
from decimal import Decimal as D
from subprocess import check_output
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
import re

base = Path(__file__).resolve().parent
def font(stem):
    def find(ext):
        return check_output(["kpsewhich",stem+ext], text=True).strip()
    face = fm.EmbeddedType1Face(find(".afm"),find(".pfb"))
    fm.registerTypeFace(face)
    fm.registerFont(fm.Font(stem,face.name,"WinAnsiEncoding"))

for name in ("lmr10", "lmri10", "lmbx10"):
    font(name)

s=(base.parent/"lower.tex").read_text(encoding="utf-8")
rows=re.findall(r"\$18\$\s*&\s*\$\[([\d.]+),([\d.]+)\]\$\s*&\s*([\d.]+)\s*&\s*([\d.]+)",s)
intervals=[(D(a),D(b),D(l)-D(u)) for a,b,l,u in rows]
assert len(intervals)==6 and all(b==a1 for (_,b,_),(a1,_,_) in zip(intervals,intervals[1:]))
d=D(".002")
assert min(v for _,_,v in intervals)==D(".00563")
C=Canvas(str(base/"comparison.pdf"),pagesize=(434,212),invariant=1,pageCompression=1)
C.setTitle("Comparison margins at j = 18")
C.setAuthor("")
navy,teal,grey,rule,light,red=map(HexColor,["#123B5B","#00776E","#385566","#C9D5DA","#EBF4F3","#894520"])
X=lambda x: 36+385*float(x)/.08
Y=lambda y: 33+155*float(y)/.055
def tx(x,y,label,font="lmr10",size=9,align="l",color=grey):
    C.setFillColor(color)
    C.setFont(font,size)
    {"l":C.drawString,"c":C.drawCentredString,"r":C.drawRightString}[align](x,y,label)
def line(x,y,xx,yy,col=rule,w=.45,dashes=None):
    C.setLineWidth(w)
    C.setStrokeColor(col)
    C.setDash(dashes or [])
    C.line(x,y,xx,yy)
    C.setDash([])
def dash(a,b,y,idx):
    x1,x2=X(a),X(b)
    col=(navy,teal)[idx]
    line(x1,y,x2,y,col,1.38,None if idx==0 else [3.25,1.85])
    for x in [x1,x2]:
        C.setStrokeColor(col)
        C.setFillColor(col)
        if idx==0: C.circle(x,y,1.57,stroke=0,fill=1)
        else: C.rect(x-1.36,y-1.36,2.72,2.72,stroke=0,fill=1)
C.setFillColor(light)
C.rect(X(.019),Y(0),X(.030)-X(.019),Y(.055)-Y(0),fill=1,stroke=0)
tx(36,200,"Lower bound minus upper bound",font="lmbx10",size=9.7,color=navy)
tx(421,200,"j = 18",font="lmri10",size=10,align="r",color=navy)
for i in range(6):
    y=Y(.01*i)
    line(36,y,421,y,grey if i==0 else rule,.65 if i==0 else .4)
    tx(29,y-3,("0" if i==0 else f".0{i}"),align="r")
for x in [intervals[0][0],*[b for _,b,_ in intervals]]:
    line(X(x),Y(0)-3,X(x),Y(0),grey,.6)
    tx(X(x),Y(0)-14,"0" if not x else f"{x:.3f}"[1:],align="c")
tx(228,3,"8s",font="lmri10",size=10,align="c")
for i,(a,b,v) in enumerate(intervals):
    dash(a,b,Y(v),0)
    dash(a,b,Y(v-d),1)
for i,title in enumerate(("Optimality","Stability")):
    y=Y(.0465-i*.004)
    line(45,y,64,y,(navy,teal)[i],1.4,None if i==0 else [3.25,1.85])
    tx(69,y-3,title,size=9,color=(navy,teal)[i])
x=X(.0245)
line(x,Y(.00563)+5,x,Y(.0209),grey,.6)
tx(x,Y(.02575),".00563",align="c",font="lmbx10",color=navy,size=8.5)
tx(x,Y(.02175),".00363",align="c",font="lmbx10",color=teal,size=8.5)
C.showPage()
C.save()
print("interval differences", intervals)
