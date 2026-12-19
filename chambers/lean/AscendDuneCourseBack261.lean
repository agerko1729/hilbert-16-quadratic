import AscendDuneCourseFlex261
import AscendDuneCoursePoly261
import AscendPullCone261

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
open Bautin.Sky.Pull (square)
def response (p:Params) (y:ℝ):=square p y-κ p*(p.k+p.q^2)*y
theorem margin (_hp:Sun p) (hk:κ p<0) (hy:0<y):
    -κ p*p.q*p.k*y≤response p y:=by
  have he:0≤1/(1+y):=by positivity
  have hf:1/(1+y)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have hg:(p.q-1/(1+y))^2≤p.k+p.q^2-p.q*p.k:=by
    unfold Params.k
    rcases le_total 0 (p.q-1/(1+y)) with hd|hd
    · have hm:=pow_le_pow_left₀ hd (sub_le_self p.q he) 2
      linarith only [hm,sq_nonneg (1-p.q)]
    have hh:=pow_le_pow_left₀ (neg_nonneg.mpr hd) (show -(p.q-1/(1+y))≤1-p.q by linarith) 2
    linarith only [hh,sq_nonneg p.q]
  unfold response square
  linarith only [mul_le_mul_of_nonpos_left hg (mul_nonpos_of_nonpos_of_nonneg hk.le hy.le)]

variable (u:Flight p.flipped)
open Bautin.Sky.Pull (W size rise size_reg rise_reg shade size_eq rise_eq)
theorem rear_bound :
    ∃ C, 0<C ∧ ∀ y, 0<y →
      |(1+y)*Bautin.Sky.Pull.shape p (u.tangent y) y|≤C ∧
      |(1+y)*Bautin.Sky.Pull.tilt p (u.tangent y) (u.ratioTerm y) y|≤C := by
  obtain ⟨D,hD⟩ := u.res_growth
  let S := u.swept ×ˢ Icc (-D) D
  let f := fun z : W => max |Bautin.Sky.Pull.size p z| |Bautin.Sky.Pull.rise p z|
  have hc : ContinuousOn f S := by
    intro z hz
    have hr := u.rate_pos hz.1
    have hh : ContinuousAt f z := (size_reg hr).abs.max (rise_reg hr).abs
    exact hh.continuousWithinAt
  obtain ⟨B,hB⟩ := ((u.swept_compact.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun y hy => ?_⟩
  have hv : shade u y∈S := ⟨u.sheet_mem hy,abs_le.mp (hD y hy)⟩
  have h := (hB (mem_image_of_mem f hv)).trans (le_max_right (1:ℝ) B)
  unfold f at h
  rw [size_eq u hy,rise_eq u hy,max_le_iff] at h
  exact h


def rear (hp:LargerSide p) : Lift u where
  f y:=Bautin.Sky.Pull.shape p (u.tangent y) y
  g y:=Bautin.Sky.Pull.tilt p (u.tangent y) (u.ratioTerm y) y
  slope _:=Bautin.Sky.Pull.move_D u hp
  bounded:=by obtain ⟨B,_,hB⟩:=rear_bound u;exact ⟨B,hB⟩
theorem rear_act (hp:LargerSide p) (hy:0<y):
    (rear u hp).act (turned p (wind p)) y=response p y:=by
  let v:=Bautin.Sky.Pull.V p
  let m:=u.tangent y
  let n:=u.ratioTerm y
  have he:Bautin.Sky.Pull.tilt p m n y * Flight.run p.flipped m y=
      RV p.flipped v m y-square p y+Bautin.Sky.Pull.shape p m y*(Rm p.flipped m y-n*y^2)-n*QV p.flipped v y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  have hh:RV p.flipped (turned p (wind p)) m y= RV p.flipped v m y-κ p*(p.k+p.q^2)*y:=by
    have ha:=hp.pos
    simp only [RV,v,turned,wind,V,Bautin.Sky.Pull.V]
    field_simp;ring
  have hv:QV p.flipped (turned p (wind p)) y=QV p.flipped v y:=rfl
  simp only [m,n] at he hh
  simp only [Lift.act,rear,signal,he,hh,hv,response];ring
theorem back (hp:Sun p) (ht:p.θ<0) (hk:κ p<0) :
    ∃l:Lift u,∃r,0<r ∧ ∀y,0<y → r*(1+y)≤1*l.act (turned p (wind p)) y:=by
  let h:=hp.large ht
  have hv:=mul_pos (mul_pos (neg_pos.mpr hk) hp.left) hp.k_pos
  apply (rear u h).flex hp.flip (by norm_num) hv
  intro y hy
  rw [one_mul,rear_act u h hy]
  exact margin hp hk hy
end Course
end Chambers.Ascend.Dune
