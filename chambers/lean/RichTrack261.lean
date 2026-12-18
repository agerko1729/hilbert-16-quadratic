import RichStreet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin Wheel Cut
variable {P:Base} {r z:ℝ} {n:Plane}
def second (P:Base) (z:ℝ) := pole P (eigenRoot P z)
def station (P:Base) (z:ℝ) : TraceWall.S := (P.W,0,second P z)
theorem Outer.other (h:Outer P r) (hz:z^2=1) :
    ContinuousAt (fun Q:Base=>second Q z) P ∧ vel P.W (second P z)=0 ∧ (second P z).2≠0 := by
  have ha:=h.pos
  have ht:=root_value ha h.disc.le hz
  have hs:=scale_live h.root h.surplus h.width ht
  refine ⟨?_,pole_eq hs ht,pole_off hs⟩
  have hr: ContinuousAt (fun v:Base=>eigenRoot v z) P := by
    unfold eigenRoot
    apply ContinuousAt.div
    · unfold D Base.h Base.a Base.b;fun_prop
    · unfold Base.a;fun_prop
    exact (mul_pos (by norm_num) ha).ne'
  have hc: ContinuousAt (fun v:Base=>scale v (eigenRoot v z)) P := by
    unfold scale Base.a Base.h Base.d;fun_prop
  have hk:=hr.div hc hs
  have hj:ContinuousAt (fun v:Base=>1/scale v (eigenRoot v z)) P := continuousAt_const.div hc hs
  exact hk.prodMk hj
theorem Outer.find (h:Outer P r) (he:vel P.W n=0) (hn:n.2≠0):
    ∃z,z^2=1 ∧ second P z=n:=by
  obtain ⟨j,hj,_,rfl⟩:=locate he hn
  rcases root_cases h.pos h.disc.le hj with e|e <;>subst j
  · exact ⟨1,by norm_num,rfl⟩
  exact ⟨-1,by norm_num,rfl⟩
theorem View.mark (v:View P n) {q:Plane} (hq:vel P.W q=0) (hd:0<det P.W q) (hn:q≠0):q=n:= by
  obtain ⟨p,rfl⟩:=surj_frame v.pair q
  rw [(v.pair.eigenvalues p).2] at hd
  rcases v.skeleton.marks ((frame_zeros v.pair _).mp hq) hd with e|e
  · exact (hn (by rw [e,v.right])).elim
  rw [e,v.left]
theorem Landing.home (h:Landing P r) :
    JoinedIn Pair.mixed (P.W,0,ocean P r) Branch.Mixed.stop:=by
  obtain ⟨v⟩:=h.outer.view h.other h.mark h.sink
  have hs:=Branch.Mixed.flat_join v.skeleton (h.line v) v.pos v.angle
  have hh:TraceWall.Wall (v.a.form (-v.a.β)) (1,0) (-1,0) 1 (-1):=hs.source_mem
  have ht:=hh.path v.pair v.direct
  rw [v.right,v.left] at ht
  exact ht.symm.trans hs
theorem Box.wall (h:Box P r) (hg:FreeWall P) (hz:vel P.W n=0) (hd:0<det P.W n) (hn:n≠0) :
    (P.W,0,n)∈Pair.mixed:=by
  have hc:=hg.1
  have ha:=h.last hz hd hn
  change TraceWall.Wall P.W 0 n 1 (-1)
  refine ⟨hc.simple,hc.infinite,?_,⟨hc.zero,by simp [hc.trace],hc.positive,by norm_num⟩,
    ⟨hz,by linarith only [ha],hd,by norm_num⟩,Ne.symm hn,fun q hq=>.inl (hc.only _ hq.1 hq.2.1 hq.2.2)⟩
  apply TraceWall.fair hc.simple hc.infinite (by rintro ⟨z,T,hz,_⟩;exact hc.no_orbit _ _ hz) hc.nocircuit
  intro p hp
  rw [hc.only _ hp.1 hp.2.1 hp.2.2,P.value]
  exact h.merit.ne
end Chambers.Sct.Rich