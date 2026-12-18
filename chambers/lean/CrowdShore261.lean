import CrowdFocusFrame261
/-! Off-axis equilibria in secant coordinates. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open SecPair.Base
variable {P : SecPair.Base}

def shore (P : SecPair.Base) (y : ℝ) : Plane := ((1+P.r*P.u*y)/arm P,y)
def chief (P : SecPair.Base) := W₀ P * cross P
def link (P : SecPair.Base) := P.r*P.u*(arm P-2)+P.d*arm P
def rate (P : SecPair.Base) := P.d*P.r*P.u+(arm P-2*P.v)*arm P
def eqn (P : SecPair.Base) (y : ℝ) := chief P*y^2+link P*y-P.a

namespace Lobe
variable (h : Lobe P)
include h
theorem chief_pos : 0<chief P := mul_pos h.wp h.cp
set_option linter.unusedSectionVars false in
theorem mark : Tests.At P.W 0 :=
  ⟨(SecWeak.origin ..).1,zero_lt_one.trans_eq (SecWeak.origin ..).2.2.symm,
    .inl ((field_trace _ _).trans (SecWeak.origin ..).2.1)⟩
theorem post : vel P.W (1,0)=0 ∧ det P.W (1,0)<0 :=
  ⟨(SecWeak.other ..).1,(SecWeak.other ..).2.2.trans_lt (neg_neg_of_pos h.peg)⟩
theorem split {z : Plane} (hz : vel P.W z=0) : z=0 ∨ z=(1,0) ∨ z=shore P z.2 := by
  have hh := congrArg Prod.fst hz
  have hv := congrArg Prod.snd hz
  simp [vel,hom,W,SecWeak.S] at hh hv
  by_cases hy : z.2=0
  · rw [hy] at hv
    rcases mul_eq_zero.mp (show z.1*(z.1-1)=0 by linarith only [hv]) with he|he
    · exact .inl (Prod.ext he hy)
    exact .inr (.inl (Prod.ext (sub_eq_zero.mp he) hy))
  right;right
  refine Prod.ext ?_ rfl
  change z.1=(1+P.r*P.u*z.2)/arm P
  apply (eq_div_iff h.ap.ne').mpr
  apply mul_right_cancel₀ hy
  unfold arm d SecPair.Base.h SecWeak.H at *
  linear_combination hh

theorem value (y : ℝ) :
    vel P.W (shore P y)=(0,eqn P y/(arm P)^2) := by
  have hn := h.ap.ne'
  ext <;> simp [vel,hom,W,SecWeak.S,shore] <;> field_simp <;>
    simp only [eqn,chief,W₀,cross,link,arm,a,d,SecPair.Base.h,SecWeak.A,SecWeak.H] <;> ring

theorem zeros (y : ℝ) : vel P.W (shore P y)=0 ↔ eqn P y=0 := by
  rw [h.value];simp [h.ap.ne']
theorem axisoff {y : ℝ} (hz : eqn P y=0) : y≠0 := by
  intro he
  simp [eqn,he,h.peg.ne'] at hz

theorem offdet (y : ℝ) : det P.W (shore P y)*arm P=2*chief P*y^2+link P*y := by
  have hn := h.ap.ne'
  simp [det,shore,W,SecWeak.S]
  field_simp
  unfold chief W₀ cross link arm a d SecPair.Base.h SecWeak.A SecWeak.H
  ring
theorem offtr (y : ℝ) : tr P.W (shore P y)*arm P=P.d+rate P*y := by
  have hn := h.ap.ne'
  simp [tr,shore,W,SecWeak.S]
  field_simp
  unfold rate arm;ring

theorem additional {y : ℝ} (he : vel P.W (shore P y)=0) : 0<det P.W (shore P y) := by
  apply pos_of_mul_pos_left (b:=arm P) _ h.ap.le
  rw [h.offdet]
  have hv := (h.zeros _).mp he
  unfold eqn at hv
  linarith only [hv,h.peg,mul_nonneg h.chief_pos.le (sq_nonneg y)]
theorem solo (z : Plane) (hz : vel P.W z=0) (hd : det P.W z≤0) : z=(1,0) := by
  rcases h.split hz with rfl|h|hv
  · exact (h.mark.det.not_ge hd).elim
  · exact h
  rw [hv] at hz hd
  exact ((h.additional hz).not_ge hd).elim
theorem simple : SimpleZeros P.W := by
  intro z hz hd
  rw [h.solo _ hz hd.le] at hd
  exact h.post.2.ne hd
theorem appears : ∃y,eqn P y=0 := by
  let k := Real.sqrt ((link P)^2+4*chief P*P.a)
  have hh : 0<chief P := h.chief_pos
  have hv := h.peg
  have he : k^2=(link P)^2+4*chief P*P.a := Real.sq_sqrt (by positivity)
  refine ⟨(k-link P)/(2*chief P),?_⟩
  unfold eqn
  field_simp
  linear_combination he
theorem full : Full P.W := by
  intro m n hv
  obtain ⟨y,hy⟩ := h.appears
  have h₁ := hv _ h.mark.zero
  have h₂ := hv _ h.post.1
  have h₃ := hv _ ((h.zeros y).mpr hy)
  have hn := h.axisoff hy
  have ha : (0:Plane)≠(1,0) := by simp [Prod.ext_iff]
  have hb : shore P y≠(0:Plane) := fun e=>hn (congrArg Prod.snd e)
  have hc : shore P y≠(1,0) := fun e=>hn (congrArg Prod.snd e)
  grind
end Lobe
end Chambers.Fence.Crowd
