import AscendDuneCourseFlex261
import AscendDuneCoursePoly261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}
variable (u:Flight p)
def rem (y:ℝ):=κ p*y*(1+y)/(Flight.run p (u.tangent y) y)^2
theorem moveD (hp:LargerSide p) (hy:0<y):
    HasDerivAt (fun y=>shape p (u.tangent y) y)
      ((tilt p (u.tangent y) (u.ratioTerm y) y-rem u y)/y) y:=by
  have hf:=u.tangent_rate hy
  have hh:=(Bautin.Sky.Press.H_D (p:=p) hf hy).fun_div (Q_D hf p) (u.run_pos hy).ne'
  apply hh.congr_deriv
  have he:=forced hp (u.tangent y) y
  have hr:=u.run_pos hy
  unfold tilt shape rem Flight.ratioTerm
  field_simp
  linear_combination -(Flight.run p (u.tangent y) y)*he
theorem rem_bound :∃C,∀y,0<y→|(1+y)*rem u y|≤C:=by
  let f:=fun v:Base=>|κ p*v.1*(1-v.1)/(Flight.rateQ p v)^2|
  have hc:ContinuousOn f u.swept:=by
    intro v hv
    have hr:=u.rate_pos hv
    have he:ContinuousAt (Flight.rateQ p) v:=by unfold Flight.rateQ;fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold f;fun_prop (disch:=positivity)
  obtain ⟨B,hB⟩:=(u.swept_compact.image_of_continuousOn hc).bddAbove
  refine ⟨B,fun y hy=>?_⟩
  have hh:=hB (mem_image_of_mem f (u.sheet_mem hy))
  have he:(1+y)*rem u y=κ p*(u.sheet y).1*(1-(u.sheet y).1)/(Flight.rateQ p (u.sheet y))^2:=by
    rw [u.rate_eq hy,show (u.sheet y).1=y/(1+y) from rfl]
    unfold rem
    have hv:=u.run_pos hy
    field_simp;ring
  rw [he];exact hh
def tail (hp:LargerSide p) : Lift u where
  f y:=shape p (u.tangent y) y
  g y:=tilt p (u.tangent y) (u.ratioTerm y) y-rem u y
  slope _:=moveD u hp
  bounded:=by
    obtain ⟨B,_,hB⟩:=Bautin.Sky.Press.bound u
    obtain ⟨C,hC⟩:=rem_bound u
    have ha:0≤C:=(abs_nonneg _).trans (hC _ zero_lt_one)
    refine ⟨B+C,fun y hy=>⟨((hB y hy).1.trans (le_add_of_nonneg_right ha)),?_⟩⟩
    rw [mul_sub];exact (abs_sub _ _).trans (add_le_add (hB y hy).2 (hC _ hy))
theorem tail_act (hp:LargerSide p) (hy:0<y):
    (tail u hp).act (wind p) y=κ p*p.k/p.A*y+rem u y*Flight.run p (u.tangent y) y:=by
  have he:tilt p (u.tangent y) (u.ratioTerm y) y * Flight.run p (u.tangent y) y=
      RV p (V p) (u.tangent y) y+shape p (u.tangent y) y*(Rm p (u.tangent y) y-u.ratioTerm y*y^2)
        -u.ratioTerm y*QV p (V p) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  simp only [Lift.act,tail,signal,sub_mul,he,RV,QV,wind];ring
theorem front (hp:Sun p) (ht:p.θ<0) (hk:κ p<0) :
    ∃l:Lift u,∃r,0<r ∧ ∀y,0<y → r*(1+y)≤(-1)*l.act (wind p) y:=by
  let h:=hp.large ht
  have hv:0< -(κ p*p.k/p.A):=neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk hp.k_pos) hp.pos)
  apply (tail u h).flex hp (by norm_num) hv
  intro y hy
  rw [tail_act u h hy]
  have hr:=u.run_pos hy
  have hw:rem u y≤0:=div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk.le hy.le) (add_pos zero_lt_one hy).le)
    (sq_nonneg _)
  linarith only [mul_nonpos_of_nonpos_of_nonneg hw hr.le]
end Course
end Chambers.Ascend.Dune
