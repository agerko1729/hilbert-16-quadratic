import CrestBuoy261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}
open Bautin (model)
variable {A B:ℝ→ℝ} {u y t:ℝ}
open Ascend (Base vertex)
open Ascend.Basin (Mark)
open Ascend.Basin.Vale (Pin wind straight steering)
variable {d:Base} {a:Patch→Plane} {i:ℝ}
open Ascend.Basin.Vale (press)
open FourCycles.Variation (b₀ Y lam)

def gust (p:Params) (x:Plane):=buoy p x+ (-(1+p.A)⁻¹)*bracket (model p) id x
theorem change_reg (p:Params):ContDiff ℝ 2 (gust p):=by
  have hv:ContDiff ℝ 2 (bracket (model p) id):=by unfold bracket wedge vel hom;fun_prop
  exact (buoy_reg p).add (contDiff_const.mul hv)
theorem change_zero (h:Mark p) (hs:Tip p s):gust p s=0:=by
  have he:vel (model p) s=0:=(field_eval ..).symm.trans hs.2.1
  simp [gust,bracket,wedge,he,buoy_zero h hs]
theorem change_fee (h:Mark p) (hi:0 ≤ i) (z:Plane):
    wedge (delta p (wind p i) z) (p.field.eval z)+op (model p) (gust p) z=
    press p i*(z.2 + i)*(p.field.eval z).2:=by
  have he:=buoy_eq h z
  have h₁:DifferentiableAt ℝ (buoy p) z:=(buoy_reg _).contDiffAt.differentiableAt (by norm_num)
  have h₂:DifferentiableAt ℝ (id:Plane→Plane) z:=differentiableAt_id
  have hv:vel (model p) z=p.field.eval z:=(field_eval ..).symm
  unfold gust;rw [wind_delta h hi,op_sum h₁ (bracket_diff h₂ _),bracket_eq h₂,pull,fderiv_id,hv]
  simp [wedge] at he ⊢
  linear_combination -he
theorem wind_raw (h:Mark p) (hs:Tip p s) (hi:0 ≤ i) (hg:0<Ascend.Shelf.grade p):
    Nonempty (Raw p (vertex p) s (wind p i)):=by
  have ht:0<press p i:=by have ha:=h.toArea.pos;unfold press;positivity
  obtain ⟨r⟩:=both h hs hi
  let w:=r.mul ht (h.toArea.pos.trans hs.1)
  refine ⟨fun z=>gust p z+1*w.U z,w.b,by simp [change_zero h hs,w.zero],?_,?_,w.endpt,w.fall,w.value,w.fine⟩
  · exact fun z hz=>(change_reg _).contDiffAt.add (contDiffAt_const.mul (w.smooth _ hz))
  intro z hz
  have h₁:DifferentiableAt ℝ (gust p) z:=(change_reg _).contDiffAt.differentiableAt (by norm_num)
  rw [op_sum h₁ ((w.smooth _ hz).differentiableAt (by norm_num)),one_mul,←add_assoc,change_fee h hi z]
  exact w.bill z hz
end Transfer
end Chambers.Crest