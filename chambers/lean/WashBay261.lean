import WashFrame261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
open FourCycles Confinement
variable {F:FourCycles.Field} {m:Plane} {y:ℝ}
variable {n:Plane} {M:Matrix2} {H:Set Plane}
theorem circle_bay (h:m∈(field f).good) (hv:0<(jac f m).1.2) (hd:0<Affine.determinant M)
    (hp:(field f).PeriodicOrbit H) (hs:Surrounds H m) (hn:n∈(field g).good) (hu:0<(jac g n).1.2)
    (he:∀t,0<t → 0<((field g).eval (launch n t)).2)
    (ht:Wheel.Turns (moved f m M) (recenter g n)):Bay (field g) n (act M '' circle m H):=by
  obtain ⟨a,b⟩:=carry_circle h hv hd hp hs
  refine ⟨hn,he,moved f m M,recenter g n,?_,a,rotor hn hu,ht.enters b,ht.pull a b⟩
  rfl
theorem inside (h:m∈(field f).good) (hh:(field f).T (1,0)=0) (hv:0<(jac f m).1.2)
    (hp:(field f).PeriodicOrbit H) (hs:Surrounds H m) (hk:launch m b∈H) (ha:0<a) (hb:a<b):
    peg a∈inner (circle m H):=by
  have he:=guard h hv hp hs
  obtain ⟨x,hx,hu⟩:=he.point (show peg 1≠0 by simp [peg])
  rw [peg_axis] at hu
  obtain ⟨z,hz,he⟩:=hu.1
  have ht:launch m x∈H:=by
    change z-m=peg x at he
    change m+peg x∈H
    rwa [←he,show m+(z-m)=z by abel]
  obtain ⟨v,hv,hm,⟨T,hT,hp⟩,rfl⟩:=hp
  have he:=NestAnnulus.unique_hit (show Loop (field f) from ⟨v,hv,hm,T,hT,hp⟩) hh h.1 hs hx (ha.trans hb) ht hk
  exact before hx hu ha.le (he.symm ▸ hb)
end Chambers.Wheel.Wash