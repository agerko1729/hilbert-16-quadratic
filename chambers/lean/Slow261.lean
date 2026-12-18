import LineLimit261
import Symmetry261

/-! Long-period limits have bounded oscillation across a parallel
family of planes. Both ends therefore converge to equilibria. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
open Chambers.Oscillation

def Slow (v : Plane) (z : ℝ → Space) : Prop :=
  ∀ (k a b c d : ℝ), a < b → b < c → c < d → ¬ crosses (test v k ∘ z) a b c d

variable {f : Coeff} {z : ℝ → Space} {p q : Space} {v : Plane}

theorem Slow.reverse (h : Slow v z) : Slow (-v) (fun t => z (-t)) := by
  rintro k a b c d ha hb hc ⟨ha',hb',hc',hd'⟩
  have h' := h (-k) (-d) (-c) (-b) (-a) (neg_lt_neg hc) (neg_lt_neg hb) (neg_lt_neg ha)
  apply h'
  have he (u : Space) : test (-v) k u = -test v (-k) u := by
    simp [test]; ring
  simp only [comp_apply,he,neg_neg_iff_pos,neg_pos] at ha' hb' hc' hd'
  exact ⟨hd',hc',hb',ha'⟩

def Quiet (v : Plane) (z : ℝ → Space) : Prop :=
  ∀ (k a b c d e : ℝ), a < b → b < c → c < d → d < e →
    0 < test v k (z a) → ¬ crosses (test v k ∘ z) b c d e

theorem Slow.quiet (h : Slow v z) : Quiet v z :=
  fun k _ b c d e _ h₁ h₂ h₃ _ => h k b c d e h₁ h₂ h₃

theorem Quiet.reverse (h : Quiet v z) : Quiet v (fun t => z (-t)) := by
  rintro k a b c d e h₁ h₂ h₃ h₄ ha ⟨hb,hc,hd,he⟩
  exact h k (-e) (-d) (-c) (-b) (-a)
    (neg_lt_neg h₄) (neg_lt_neg h₃) (neg_lt_neg h₂) (neg_lt_neg h₁) he ⟨hd,hc,hb,ha⟩

theorem Quiet.ordered (h : Quiet v z) (hp : p ∈ omega z) (hq : q ∈ omega z)
    {k : ℝ} (ha : test v k p < 0) : test v k q ≤ 0 := by
  by_contra! hb
  have hs := ((test_cont v k).tendsto p).eventually (eventually_lt_nhds ha)
  have ht := ((test_cont v k).tendsto q).eventually (eventually_gt_nhds hb)
  obtain ⟨r,_,hr⟩ := visit hq ht 0
  obtain ⟨a,hra,ha'⟩ := visit hp hs r
  obtain ⟨b,hab,hb'⟩ := visit hq ht a
  obtain ⟨c,hbc,hc'⟩ := visit hp hs b
  obtain ⟨d,hcd,hd'⟩ := visit hq ht c
  exact h k r a b c d hra hab hbc hcd hr ⟨ha',hb',hc',hd'⟩

theorem Quiet.level (h : Quiet v z) (hp : p ∈ omega z) (hq : q ∈ omega z)
    {k : ℝ} (hw : 0 < p.2) (he : test v k p = 0) : test v k q = 0 := by
  have hc : Continuous (fun s => test v s q) := by unfold test; fun_prop
  apply le_antisymm
  · apply le_of_tendsto ((hc.tendsto k).mono_left (nhdsWithin_le_nhds (s:=Ioi k)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply h.ordered hp hq
    unfold test at he ⊢
    linarith [mul_lt_mul_of_pos_right (show k<t from ht) hw]
  · apply ge_of_tendsto ((hc.tendsto k).mono_left (nhdsWithin_le_nhds (s:=Iio k)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra! hn
    have h' := h.ordered hq hp hn
    unfold test at he h'
    linarith [mul_lt_mul_of_pos_right (show t<k from ht) hw]

theorem Quiet.end_top (h : Quiet v z) (hv : v ≠ 0)
    (hz : Solution f z) (hfin : (fixed f).Finite) :
    ∃ p ∈ fixed f, Tendsto z atTop (𝓝 p) := by
  suffices hs : (omega z).Subsingleton by
    obtain ⟨p,hp,he,ht⟩ := end_eq hz hs
    exact ⟨p,⟨hp,he⟩,ht⟩
  by_cases he : ∀ p ∈ omega z, p.2 = 0
  · exact equator_end hz hfin he
  push Not at he
  obtain ⟨p,hp,hw⟩ := he
  have hw' := lt_of_le_of_ne (in_disk hz hp).2 hw.symm
  let k := (v.1*p.1.2 - v.2*p.1.1) / p.2
  have hk : test v k p = 0 := by unfold k test; rw [div_mul_cancel₀ _ hw,sub_self]
  exact line_end hz hfin hv (fun _ hq => h.level hp hq hw' hk)

theorem reverse_solution (hz : Solution f z) : Solution ((-1:ℝ) • f) (fun t => z (-t)) := by
  refine ⟨fun _ => hz.mem _,fun t => ?_⟩
  rw [smul_compact]
  exact (hz.ode (-t)).scomp t (hasDerivAt_neg t)

theorem fixed_reverse (f : Coeff) : fixed ((-1:ℝ) • f) = fixed f := by
  ext p
  change (_ ∧ compact ((-1:ℝ) • f) p = 0) ↔ _
  rw [smul_compact,neg_one_smul,neg_eq_zero]
  rfl

theorem Quiet.end_bot (h : Quiet v z) (hv : v ≠ 0)
    (hz : Solution f z) (hfin : (fixed f).Finite) :
    ∃ p ∈ fixed f, Tendsto z atBot (𝓝 p) := by
  obtain ⟨p,hp,hp'⟩ := h.reverse.end_top hv (reverse_solution hz)
    ((fixed_reverse f).symm ▸ hfin)
  rw [fixed_reverse] at hp
  exact ⟨p,hp,by simpa [Function.comp_def] using hp'.comp tendsto_neg_atBot_atTop⟩

theorem Slow.end_top (h : Slow v z) (hv : v ≠ 0)
    (hz : Solution f z) (hfin : (fixed f).Finite) :
    ∃ p ∈ fixed f, Tendsto z atTop (𝓝 p) := h.quiet.end_top hv hz hfin

theorem Slow.end_bot (h : Slow v z) (hv : v ≠ 0)
    (hz : Solution f z) (hfin : (fixed f).Finite) :
    ∃ p ∈ fixed f, Tendsto z atBot (𝓝 p) := h.quiet.end_bot hv hz hfin

theorem slow_limit {ι : Type*} {l : Ultrafilter ι} {F : ι → Coeff}
    {x : ι → ℝ → Space} {T : ι → ℝ} (hz : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (x n) (T n))
    (ht : Tendsto T l atTop) (hx : ∀ t, Tendsto (fun n => x n t) l (𝓝 (z t))) :
    ∃ v, v ≠ 0 ∧ Slow v z := by
  choose V hV hV' using fun n => unit_root (F n)
  obtain ⟨v,hv,hv'⟩ := (isCompact_sphere 0 1).ultrafilter_le_nhds' (l.map V)
    (show ∀ᶠ n in (l:Filter ι), V n ∈ Metric.sphere 0 1 from Eventually.of_forall hV)
  have hn (q : Plane) (hq : q ∈ Metric.sphere 0 1) : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨v,hn _ hv,?_⟩
  rintro k a b c d ha hb hc ⟨ha',hb',hc',hd'⟩
  have hg : Continuous (fun u : Plane × Space => test u.1 k u.2) := by unfold test; fun_prop
  have hh (t : ℝ) : Tendsto (fun n => test (V n) k (x n t)) l (𝓝 (test v k (z t))) :=
    (hg.tendsto _).comp ((show Tendsto V l (𝓝 v) from hv').prodMk_nhds (hx t))
  have absurdity : ∀ᶠ n in (l:Filter ι), False := by
    filter_upwards [hz, ht.eventually (eventually_gt_atTop (d-a)),
      (hh a).eventually (eventually_lt_nhds ha'),(hh b).eventually (eventually_gt_nhds hb'),
      (hh c).eventually (eventually_lt_nhds hc'),(hh d).eventually (eventually_gt_nhds hd')]
      with n h h' a' b' c' d'
    exact excludes h (hn _ (hV n)) (hV' n) k ha hb hc h' ⟨a',b',c',d'⟩
  exact absurdity.exists.choose_spec

end Chambers.Limit
