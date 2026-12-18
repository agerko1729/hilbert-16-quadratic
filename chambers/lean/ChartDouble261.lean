import ChartSecant261
import ChartMixed261

/-! Slopes and angular-sector signs on secants between the two
marks of equal stability, in leading degree zero. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {s : ℝ} {p q : Plane}

def Double (w : Profile) := w = (3,2,2,0) ∨ w = (3,2,0,2)
def sign1 (_ : Coeff) (v : Plane) := v.1*v.2
def sign2 (f : Coeff) (v : Plane) := ang f v*v.2
def SomePos (sg : Coeff → Plane → ℝ) (f : Coeff) := ∃ p ∈ marks f, ∃ q ∈ marks f, 0 < sg f (p-q)
open Classical in
def double (f : Coeff) : ℕ :=
  (if SomePos sign1 f then 2 else 0) + (if SomePos sign2 f then 1 else 0)

theorem Double.count (hf : f ∈ U) (h : Double (profile f)) :
    angularTag f = 3 ∧ leadingTag f = 0 ∧ (marks f).ncard = 2 ∧ AllSame f := by
  have he := (Zeros.profile_index hf).2
  rw [mark_count hf]
  simp only [profile,Zeros.counts,Double,Prod.mk.injEq] at h
  exact ⟨by omega,by omega,by omega,same_of_count hf (by omega)⟩

theorem exists_sign {sg : Coeff → Plane → ℝ} (hf : f ∈ U)
    (hsg : Continuous (fun v : Coeff × Plane => sg v.1 v.2))
    (hz : ∀ g, sg g 0 = 0)
    (hn : ∀ p ∈ marks f, ∀ q ∈ marks f, p ≠ q → sg f (p-q) ≠ 0) :
    ∀ᶠ g in 𝓝 f, SomePos sg g ↔ SomePos sg f := by
  obtain ⟨b,hb,he⟩ := mark_branches hf
  have hs : (marks f).Finite := (Zeros.finite (regular_of_mem hf) (simple_of_mem hf)).subset
    fun _ h => h.1
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ marks f, ∀ q ∈ marks f, 0 < sg g (b p g-b q g) ↔ 0 < sg f (p-q) := by
    apply hs.eventually_all.mpr; intro p hp
    apply hs.eventually_all.mpr; intro q hq
    by_cases h : p = q
    · simp [h,hz]
    have hc : ContinuousAt (fun g => sg g (b p g-b q g)) f :=
      hsg.continuousAt.comp (continuousAt_id.prodMk ((hb _ hp).continuous.sub (hb _ hq).continuous))
    exact stable_sign (by simpa [(hb _ hp).start,(hb _ hq).start] using hc.tendsto) (hn p hp q hq h)
  filter_upwards [he,hh] with g hg hh
  constructor
  · rintro ⟨p,hp,q,hq,ht⟩
    obtain ⟨u,hu,rfl⟩ := hg.2.2 hp
    obtain ⟨v,hv,rfl⟩ := hg.2.2 hq
    exact ⟨_,hu,_,hv,(hh _ hu _ hv).mp ht⟩
  rintro ⟨p,hp,q,hq,ht⟩
  exact ⟨_,hg.1 hp,_,hg.1 hq,(hh _ hp _ hq).mpr ht⟩

theorem double_local (hf : f ∈ U) (hm : Double (profile f)) (h : Form f) :
    ∀ᶠ g in 𝓝 f, double g = double f := by
  obtain ⟨_,hl,_,ht⟩ := hm.count hf
  have hc : 0 < f 5 := by rcases h.tags with h|h; exact h.2.2.1; omega
  have hs (p : Plane) (hp : p ∈ marks f) (q : Plane) (hq : q ∈ marks f) (hn : p ≠ q) :
      sign1 f (p-q) ≠ 0 ∧ sign2 f (p-q) ≠ 0 := by
    have he := ht q hq p hp
    have hy := sub_ne_zero.mpr (same_y h.1 hq hp hn he)
    exact ⟨mul_ne_zero (sub_ne_zero.mpr (low_distinct h.1 hc hp hq hn)) hy,
      mul_ne_zero (same_secant hq hp hn he) hy⟩
  have ha := exists_sign (sg:=sign1) hf (by unfold sign1; fun_prop) (by simp [sign1])
    (fun p hp q hq hn => (hs p hp q hq hn).1)
  have hb := exists_sign (sg:=sign2) hf (by unfold sign2 ang hom; fun_prop) (by simp [sign2])
    (fun p hp q hq hn => (hs p hp q hq hn).2)
  filter_upwards [ha,hb] with g ha hb
  classical
  unfold double
  rw [ha,hb]

theorem scale_sign {sg : Coeff → Plane → ℝ} (h : Pushes (scale s) 0 f g)
    (he : ∀ v, 0 < sg g (act (scale s) v) ↔ 0 < sg f v) : SomePos sg g ↔ SomePos sg f := by
  constructor
  · rintro ⟨p,hp,q,hq,ht⟩
    have ha := act_inv (scale s) p h.nonsingular
    have hb := act_inv (scale s) q h.nonsingular
    rw [←ha,scale_marks h] at hp
    rw [←hb,scale_marks h] at hq
    rw [←ha,←hb,←act_sub,he] at ht
    exact ⟨_,hp,_,hq,ht⟩
  rintro ⟨p,hp,q,hq,ht⟩
  exact ⟨_,(scale_marks h p).2 hp,_,(scale_marks h q).2 hq,by rwa [←act_sub,he]⟩

theorem double_scale (hs : 0 < s) (h : Pushes (scale s) 0 f g) : double g = double f := by
  have h1 (v : Plane) : sign1 g (act (scale s) v) = s * sign1 f v := by
    simp [sign1,scale_act]; ring
  have h2 (v : Plane) : sign2 g (act (scale s) v) = s^2 * sign2 f v := by
    unfold sign2; rw [h.angular,scale_act]; simp [determinant,scale,wedge]; ring
  have ha := scale_sign (sg := sign1) h (fun v => by rw [h1,mul_pos_iff_of_pos_left hs])
  have hb := scale_sign (sg := sign2) h (fun v => by rw [h2,mul_pos_iff_of_pos_left (pow_pos hs 2)])
  classical
  unfold double
  rw [ha,hb]

theorem double_label : Label Double double :=
  ⟨fun _ hf hp => ⟨(hp.count hf).1,by rw [(hp.count hf).2.1]; norm_num⟩,fun _ => double_local,
    fun _ _ _ hs he _ => double_scale hs he⟩

end Chambers.Chart
