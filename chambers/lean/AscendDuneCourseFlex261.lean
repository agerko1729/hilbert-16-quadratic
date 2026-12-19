import AscendDuneChannelHitch261
import AscendPressBend261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

variable {u:Flight p} {d:Base}
def signal (u:Flight p) (d:Base) (f g:ℝ→ℝ) (y:ℝ):=
  RV p d (u.tangent y) y+f y*(Rm p (u.tangent y) y-u.ratioTerm y*y^2)-
    u.ratioTerm y*QV p d y-g y*Flight.run p (u.tangent y) y
structure Lift (u:Flight p) where
  f:ℝ→ℝ
  g:ℝ→ℝ
  slope:∀y,0<y→HasDerivAt f (g y/y) y
  bounded:∃B,∀y,0<y→|(1+y)*f y|≤B ∧ |(1+y)*g y|≤B
theorem allowance (u:Flight p) (hp:Sun p) {b : ℝ} (hb : 0<b) :
    ∃ c d, 0<d ∧ ∀ v∈u.swept, d≤b*v.1+c*(-bendK p 0 v) := by
  let f := fun z : ℝ × Base => b*z.2.1+z.1*(-bendK p 0 z.2)
  have hc : Continuous f := by unfold f bendK;fun_prop
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v∈u.swept,v∈u.swept → 0<t → 0<f (t,v) := by
    apply u.swept_compact.eventually_forall_of_forall_eventually
    intro v hv
    rcases (u.swept_mem hv).1.lt_or_eq with hl|he
    · have hh : 0<f (0,v) := by simp [f,mul_pos hb hl]
      exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ h _ _ => h)
    have hk : 0< -bendK p 0 v := by
      have ha:=hp.pos
      have hq:=hp.left
      have hg:=hp.g_pos
      have hd:0<Bautin.Sky.dip p:=by unfold Bautin.Sky.dip; positivity
      simp [bendK,←he]
      linarith only [hg,mul_pos hq hd]
    have hg : Continuous (fun z : ℝ × Base => -bendK p 0 z.2) := by unfold bendK;fun_prop
    filter_upwards [hg.continuousAt.eventually_mem (Ioi_mem_nhds hk)] with z hz hv ht
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (u.swept_mem hv).1) (mul_pos ht hz)
  obtain ⟨c,hc',hv⟩ := (eventually_mem_nhdsWithin.and
    (h.filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  have hm : Continuous (fun v => f (c,v)) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v,hv',hl⟩ := u.swept_compact.exists_isMinOn ⟨_,u.sheet_mem zero_lt_one⟩ hm.continuousOn
  exact ⟨c,f (c,v),hv _ hv' hv' hc',fun _ h => hl h⟩


def Lift.edit (h:Lift u) (a:ℝ) : Lift u where
  f y := h.f y+a/(1+y)
  g y := h.g y-a*y/(1+y)^2
  slope y hy:=by
    have hd:=(hasDerivAt_const y a).fun_div ((hasDerivAt_id' y).const_add 1) (by positivity)
    apply ((h.slope _ hy).fun_add hd).congr_deriv
    field_simp;ring
  bounded:=by
    obtain ⟨B,hB⟩:=h.bounded
    refine ⟨B+|a|,fun y hy => ?_⟩
    have h₁ : (1+y)*(h.f y+a/(1+y))=(1+y)*h.f y+a := by field_simp
    have h₂ : (1+y)*(h.g y-a*y/(1+y)^2)=(1+y)*h.g y-a*Flight.wing y := by unfold Flight.wing;field_simp
    rw [h₁,h₂]
    refine ⟨(abs_add_le _ _).trans (add_le_add_left (hB y hy).1 _), (abs_sub _ _).trans (add_le_add (hB y hy).2 ?_)⟩
    rw [abs_mul,abs_of_pos (Flight.wing_range hy).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (Flight.wing_range hy).2.le
def Lift.act (h:Lift u) (d:Base):=signal u d h.f h.g
theorem Lift.adjust (h:Lift u) (a:ℝ) (hy:0<y):
    (h.edit a).act d y=h.act d y+(1+y)*a*bendK p 0 (u.sheet y):=by
  simp only [act,edit,signal,Rm,bendK,Flight.sheet,Flight.run,Flight.wing]
  field_simp;ring
theorem Lift.flex (h:Lift u) (hp:Sun p) (hs:s^2=1) (ht:0<t)
    (hb:∀y,0<y→t*y≤s*h.act d y):
    ∃l:Lift u,∃r,0 < r ∧ ∀ y,0<y → r *(1+y)≤s*l.act d y:=by
  obtain ⟨a,r,hr,ha⟩:=allowance u hp ht
  refine ⟨h.edit (-s*a),r,hr,fun y hy=>?_⟩
  rw [h.adjust _ hy]
  have hh:=mul_le_mul_of_nonneg_right (ha _ (u.sheet_mem hy)) (add_pos zero_lt_one hy).le
  rw [show (u.sheet y).1=y/(1+y) from rfl] at hh
  field_simp at hh
  have he:s*((1+y)*(-s*a)*bendK p 0 (u.sheet y))= -(1+y)*a*bendK p 0 (u.sheet y):=by
    linear_combination -(1+y)*a*bendK p 0 (u.sheet y)*hs
  rw [mul_add s,he]
  linarith only [hh,hb _ hy]
end Course
end Chambers.Ascend.Dune
