import DuplexGlobal261
import AscendRootsMap261

/-! The chamber comparison uses the actual affine and time
normalization of a field, and the signs of its two traces. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open Offset (Raw)
variable {p : Params} {c : Raw} {m n : Plane}

theorem Bay.positive_roots (h : Bay p) (hz : ∀ z, p.field.eval z=0 → 0<z.2*p.field.trace z) : Hub p := by
  refine ⟨h,?_⟩
  have hq := h.q
  have ha := h.A
  have ht := h.t
  have h₀ : 0<quartic p 0 := by simp [quartic];positivity
  have hc : Continuous (quartic p) := by unfold quartic;fun_prop
  intro x hx hn
  by_contra! hh
  have h₁ : quartic p x≤0 := by rw [value hn];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh
  obtain ⟨y,hy,he⟩ : ∃ y∈Icc (-1) p.A,quartic p y=0 := by
    rcases lt_or_gt_of_ne hn with hm|hm
    · obtain ⟨y,hy,he⟩ := intermediate_value_Icc hm.le hc.continuousOn ⟨h₁,h₀.le⟩
      exact ⟨y,⟨hx.1.trans hy.1,hy.2.trans ha.le⟩,he⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hm.le hc.continuousOn ⟨h₁,h₀.le⟩
    exact ⟨y,⟨neg_one_lt_zero.le.trans hy.1,hy.2.trans hx.2⟩,he⟩
  have hu : y≠0 := fun e => h₀.ne' (e ▸ he)
  rw [value hu] at he
  have hf := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu)
  have hd : p.field.eval (p.xNull y,y)=0 := by rw [p.field_nullcline hu,hf];rfl
  have ho := hz (p.xNull y,y) hd
  rw [p.trace_nullcline hu (by linarith only [hq]),Params.h,mul_div_cancel₀ _ hu] at ho
  exact ho.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (by linarith only [hy.1]))

theorem normalized (h : Ends c m n) (hb : 0<c.B) (hm : 0<tr c.make m) (hn : tr c.make n<0)
    (w : (Tests.chart c).Roots) : Hub w.params := by
  have ha : Bay w.params := by
    refine ⟨h.lo,sub_pos.mpr h.hi,div_pos w.hr w.hs,?_⟩
    change 1+4*(1-c.q)*(c.C/c.B^2)<0
    rw [show 1+4*(1-c.q)*(c.C/c.B^2)=(c.B^2+4*(1-c.q)*c.C)/c.B^2 by field_simp]
    exact div_neg_of_neg_of_pos h.gap (sq_pos_of_pos hb)
  apply ha.positive_roots
  have ho : 0<w.change.scale := inv_pos.mpr (mul_pos hb w.hs)
  intro a he
  obtain ⟨z,rfl⟩ := w.change.map.surjective a
  have hv := w.change.symm.equilibrium he
  change (Tests.chart c).field.eval (w.change.map.symm (w.change.map z))=0 at hv
  rw [Homeomorph.symm_apply_apply,←Tests.spec,field_eval] at hv
  rw [w.ordinate,Tests.Roots.scalar,show (Tests.chart c).field.trace z = tr c.make z by rw [←Tests.spec,field_trace]]
  rcases h.list z hv with rfl|rfl
  · exact mul_pos (div_pos h.high w.hs) (mul_pos ho hm)
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos h.low w.hs) (mul_neg_of_pos_of_neg ho hn)

theorem from_model (w : (Tests.chart c).Roots) (hb : 0<c.B) (hu : c.make∈U) :
    JoinedIn U c.make (model w.params) :=
  Ascend.directed_model w (inv_pos.mpr (mul_pos hb w.hs)) hu

end Chambers.Fence.Two
