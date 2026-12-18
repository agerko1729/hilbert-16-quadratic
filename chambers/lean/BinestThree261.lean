import BinestStep261
import BinestSwap261

/-! Compact subdivision of the sliding path along the
trace wall in the three-direction sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

def side : Set S := {v | v.1.Band v.2 ∧ v.2=v.1.right}
def twin : Set S := {v | v ∈ side ∧ v.1.rise=v.1.fall}
theorem side_slab : side ⊆ slab := fun _ h => h.1
theorem twin_side : twin ⊆ side := fun _ h => h.1

private theorem march {P : ℝ → Prop} {s : ℝ} (hs : 1 ≤ s) (hp : P 1)
    (hh : ∀ᶠ d in 𝓝 (0:ℝ), ∀ x ∈ Icc 1 s, 0 ≤ d → x+d ≤ s → P x → P (x+d)) : P s := by
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-1)/δ)
  have hn' := (div_nonneg (sub_nonneg.mpr hs) hd.le).trans_lt hn
  let d := (s-1)/(n:ℝ)
  have hr : 0 ≤ d := div_nonneg (sub_nonneg.mpr hs) hn'.le
  have he : (n:ℝ)*d = s-1 := mul_div_cancel₀ _ hn'.ne'
  have hlt : d < δ := (div_lt_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ hd).mp hn])
  have hstep := hδ (show d ∈ Metric.ball 0 δ by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg hr] using hlt)
  have hlim (k : ℕ) (hk : k ≤ n) : 1+(k:ℝ)*d ≤ s := by
    linarith only [he,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ n) hr]
  have hi (k : ℕ) : k ≤ n → P (1+(k:ℝ)*d) := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      intro hk
      have hk' := (Nat.le_succ k).trans hk
      have hl := hlim k.succ hk
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at hl ⊢
      exact hstep _ ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hr),hlim k hk'⟩ hr hl (ih hk')
  simpa [he] using hi n le_rfl

theorem Band.advance {w : Data} (h : w.Band w.right) (hq : 0 < w.q)
    {s : ℝ} (hs : 1 ≤ s) (ht : s*w.fall ≤ w.rise) : (w.slide s).Band (w.slide s).right := by
  apply march (P:=fun x => (w.slide x).Band (w.slide x).right) hs (by rwa [slide_one])
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  let r := fun z : ℝ × ℝ => 1+z.1/z.2
  let F := fun z : ℝ × ℝ => 4*(r z)^2*(z.2*w.B)*(z.2*w.Y)-(r z-1)^2*(w.slide z.2).cost (r z)
  have hu := h.valid.roots
  have hpos := zero_lt_one.trans_le hx.1
  have hc : ContinuousAt F (0,x) := by
    unfold F cost fall slide r;dsimp only;fun_prop (disch := positivity)
  have hp : 0 < F (0,x) := by
    have ha := hu.B
    have hb := hu.Y
    simp only [F,r,zero_div,add_zero,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero]
    positivity
  filter_upwards [hc.tendsto.eventually (lt_mem_nhds hp),
    (continuous_snd.tendsto ((0:ℝ),x)).eventually (lt_mem_nhds hpos)] with z hz hu' hd hlim ha
  have he : r z*z.2=z.2+z.1 := by unfold r;rw [add_mul,one_mul,div_mul_cancel₀ _ hu'.ne']
  have hr : 1 ≤ r z := le_add_of_nonneg_right (div_nonneg hd hu'.le)
  have hr' : r z*(w.slide z.2).fall ≤ (w.slide z.2).rise := by
    rw [slide_fall,slide_rise,←mul_assoc,he]
    exact (mul_le_mul_of_nonneg_right hlim hu.falling.le).trans ht
  have hb := ha.step hq hr hr' (sub_pos.mp hz).le
  rwa [slide_slide,he] at hb

theorem Band.three_right {w : Data} (h : w.Band w.right) (hq : 0 < w.q) :
    ∃ v : Data, w.q=v.q ∧ v.rise=v.fall ∧ JoinedIn side (w,w.right) (v,v.right) := by
  let s := w.rise/w.fall
  have hu := h.valid.roots.falling
  have hs : 1 ≤ s := (le_div_iff₀ hu).mpr (by simpa using h.upper hq)
  have ht : s*w.fall=w.rise := div_mul_cancel₀ _ hu.ne'
  let L := fun t : ℝ => w.slide (1+t*(s-1))
  have hc : Continuous L := by unfold L slide;fun_prop
  refine ⟨w.slide s,rfl,by rw [slide_rise,slide_fall,ht],?_⟩
  have hL : Continuous (fun t => (L t,(L t).right)) := hc.prodMk (continuous_right.comp hc)
  apply JoinedIn.ofLine hL.continuousOn (by simp [L,slide_one]) (by simp [L])
  rintro _ ⟨t,hv,rfl⟩
  have h₁ : 1 ≤ 1+t*(s-1) := le_add_of_nonneg_right (mul_nonneg hv.1 (sub_nonneg.mpr hs))
  have h₂ : 1+t*(s-1) ≤ s := by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hs) hv.2]
  exact ⟨h.advance hq h₁ ((mul_le_mul_of_nonneg_right h₂ hu.le).trans_eq ht),rfl⟩

end Chambers.Binest.Data
