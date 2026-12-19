import SkiesAshJet261
import SkiesAshMargin261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

namespace March
variable {a:ℝ}

open Bautin.Sky (Flight)
open Bautin.Sky.Pull (Rm RV QV recoil)
open Bautin.Sky.Press (V shape rock rim_bound rim_D stroke levy)
open Dune.Course (Lift signal)
open Larch.Dent (swell arc)

def rim (u:Flight p) (h:Bank p):Lift u:=
  ⟨fun y=>shape p (u.tangent y) y,fun y=>rock p (u.tangent y) (u.ratioTerm y) y,fun _ hy=>rim_D u h.range hy,rim_bound u⟩
theorem press (u:Flight p) (h:Bank p) (d:Base) {s e:ℝ} (he:0<e)
    (h₁:d.1=s*(V p).1) (h₂:d.2.1=s*(V p).2.1-2*p.A*e) (h₃:d.2.2=s*(V p).2.2+p.A^2*e):
    ∃l:Lift u,∃r>0,∀y,0<y → r*size y≤e*y^2+l.act d y:=by
  obtain ⟨t,ht,hg⟩:=bulge u h he
  let k:=swell u h.pos
  let l:=Yew.addscaled (rim u h) k s t
  have hu:stroke p d=s:=by
    unfold stroke;rw [h₁];exact mul_div_cancel_right₀ _ (Bautin.Sky.Press.Larch.stem h).ne
  refine ⟨l,t^2,sq_pos_of_pos ht,fun y hy=>?_⟩
  have hf:=Bautin.Sky.Press.Larch.edit_rate u h d hy
  dsimp only at hf
  rw [hu,h₂,h₃] at hf
  simp only [levy,FourCycles.Variation.κ,h.toRest.flat,neg_zero,zero_div,zero_mul,mul_zero,zero_add] at hf
  have hj:e*y^2+l.act d y=e*(y-p.A)^2+t*k.act 0 y:=by
    have hr:RV p 0 (u.tangent y) y=0:=by simp [RV]
    have hs:QV p 0 y=0:=by simp [QV]
    simp only [l,Yew.addscaled,rim,Lift.act,signal,hr,hs]
    linear_combination hf
  rw [hj];exact hg y hy
theorem apply_press (h:Clear v p) (ha:a∈Icc p.A (top p)) (u:Flight (walk p a)):
    ∃l:Lift u,∃r>0,∀y,0<y → r*size y≤loss p a*y^2+l.act (jet p a) y:=
  press u (tree h ha) (jet p a) (paid h.tree h.power ha.1) (jet_A h ha).symm rfl rfl
variable {u:Flight p} {c:Params} {d:Base}
theorem load (l:Lift u) (hq:c.q=p.q) (ha:c.A=p.A+x*d.1) (hy:0<y):
    l.load c x y=(c.C-p.C)*y^2+(c.e-p.e-x*d.2.1)*y+(c.j-p.j-x*d.2.2)+
      x*l.act d y+x^2*recoil p d (l.f y) (l.g y) y:=by
  let z:Params:={c with C:=p.C}
  have he:l.load c x y=(c.C-p.C)*y^2+l.load z x y:=by
    unfold Lift.load
    generalize l.left x y=m
    generalize l.right x y=n
    simp only [Bautin.Sky.res,Flight.run,Bautin.Sky.off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,z]
    ring
  rw [he,l.press (c:=z) hq rfl ha hy]
  simp only [z];ring
def lower (p c:Params) (d:Base) (e r M x:ℝ):=
  0<c.C-p.C-x*e+x*r∧0<c.e-p.e-x*d.2.1+x*r∧0<c.j-p.j-x*d.2.2+x*r-x^2*M
theorem points (l:Lift u) (e r:ℝ) (hl:∀y,0<y → r*size y≤e*y^2+l.act d y):
    ∃M,∀(c:Params)(x:ℝ),c.q=p.q→c.A=p.A+x*d.1→0<x→lower p c d e r M x→∀y,0<y→0<l.load c x y:=by
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.remainder p d B
  refine ⟨M,fun c x hq ha hx hh y hy=>?_⟩
  rw [load l hq ha hy]
  have he:=mul_le_mul_of_nonneg_left (hl y hy) hx.le
  unfold size at he
  linarith only [he,mul_pos hh.1 (sq_pos_of_pos hy),mul_pos hh.2.1 hy,hh.2.2,
    mul_le_mul_of_nonneg_left (hM _ _ _ hy (hB y hy).1 (hB y hy).2) (sq_nonneg x)]
end March
end Chambers.Skies.Median.Haven.Ash