import ChartSecant261
import ChartMixed261

/-! A transverse hyperbola cannot degenerate in the profiles with
three finite sources or three finite sinks. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {s : ℝ} {p q r : Plane}

def Triple (w : Profile) := w = (3,1,3,0) ∨ w = (3,1,0,3)
def triple (f : Coeff) : ℕ := if 0 < f 6 then 1 else 0

theorem Triple.count (hf : f ∈ U) (h : Triple (profile f)) :
    angularTag f = 3 ∧ leadingTag f = 2 ∧ (marks f).ncard = 3 ∧ AllSame f := by
  have he := (Zeros.profile_index hf).2
  rw [mark_count hf]
  simp only [profile,Zeros.counts,Triple,Prod.mk.injEq] at h
  exact ⟨by omega,by omega,by omega,same_of_count hf (by omega)⟩

theorem axial_sign (h : Rect f) (hc : f 5 < 0)
    (hp : p ∈ marks f) (hq : q ∈ marks f)
    (ha : p.1 = 0) (hb : q.1 = 0) (hn : p.2 < q.2) :
    p.2 < 0 ∧ 0 < q.2 ∧ 0 < f 0 := by
  have hd := axial_pair hp.1 hq.1 ha hb (fun hh => hn.ne (congrArg Prod.snd hh))
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  let c := f 5*(p.2-q.2)
  have ht : 0 < c := mul_pos_of_neg_of_neg hc (sub_neg.mpr hn)
  have hs : det f p = -p.2*c := by
    simp [det,h1,h2,h3,h4,h5,ha,c]; linear_combination p.2*hd
  have hu : det f q = q.2*c := by
    simp [det,h1,h2,h3,h4,h5,hb,c]; linear_combination -q.2*hd
  have hv := pos_of_mul_pos_left (hs ▸ hp.2) ht.le
  have hw := pos_of_mul_pos_left (hu ▸ hq.2) ht.le
  have hy := neg_pos.mp hv
  have he : f 0 = f 5*p.2*q.2 := by
    have he := congrArg Prod.fst hp.1
    simp [vel,hom,ha] at he
    linear_combination he - p.2*hd
  exact ⟨hy,hw,he.symm ▸ mul_pos (mul_pos_of_neg_of_neg hc hy) hw⟩

theorem triple_ne (hf : f ∈ U) (hm : Triple (profile f)) (h : Form f) : f 6 ≠ 0 := by
  intro hz
  obtain ⟨_,ht,hn,hs⟩ := hm.count hf
  have hk : 1 < f 3 ∧ f 5 < 0 := by rcases h.tags with h|h; omega; exact ⟨h.1,h.2.1⟩
  obtain ⟨r,hr,hx⟩ := not_all_axial h (by omega) (by omega)
  have hy : r.2 = 0 := (mul_eq_zero.mp (by simpa [hz] using h.1.xy hr.1)).resolve_left hx
  have hr' := h.1.on_axis hz hr hx
  have ha (p : Plane) (hp : p ∈ marks f) (he : p ≠ r) : p.1 = 0 := by
    have hu := same_y h.1 hr hp he (hs r hr p hp)
    rw [hy] at hu
    exact (mul_eq_zero.mp (by simpa [hz] using h.1.xy hp.1)).resolve_right hu
  have hh (p : Plane) (hp : p ∈ marks f) : 0 < r.1*tr f p := by
    have he : 0 < (r.1*tr f p)*(tr f r)^2 := by
      linarith only [mul_pos hr' (hs r hr p hp)]
    exact pos_of_mul_pos_left he (sq_nonneg _)
  have hc (p q : Plane) (hp : p ∈ marks f) (hq : q ∈ marks f)
      (ha : p.1 = 0) (hb : q.1 = 0) (hn : p.2 < q.2) : False := by
    obtain ⟨h1,h2,h3⟩ := axial_sign h.1 hk.2 hp hq ha hb hn
    have hv := mul_pos (hh p hp) h2
    have hw := mul_neg_of_pos_of_neg (hh q hq) h1
    rw [h.1.trace,ha] at hv
    rw [h.1.trace,hb] at hw
    have ht : 0 < r.1*f 1*(q.2-p.2) := by linarith only [hv,hw]
    have he := pos_of_mul_pos_left ht (sub_pos.mpr hn).le
    have he' := congrArg Prod.fst hr.1
    simp [vel,hom,hy] at he'
    linarith only [he,he',h3,mul_nonneg (zero_lt_one.trans hk.1).le (sq_nonneg r.1)]
  have hex : ∃ p ∈ marks f, p ≠ r := by
    by_contra! he
    have hu := ncard_le_ncard (show marks f ⊆ {r} from he); rw [ncard_singleton] at hu; omega
  obtain ⟨p,hp,hne⟩ := hex
  have he : marks f ⊆ {p,r} := by
    intro q hq
    rcases eq_or_ne q r with rfl|he
    · simp
    have hr := ha q hq he
    have hs := ha p hp hne
    rcases lt_trichotomy p.2 q.2 with hh|hh|hh
    · exact (hc _ _ hp hq hs hr hh).elim
    · rw [Prod.ext (hr.trans hs.symm) hh.symm]; simp
    exact (hc _ _ hq hp hr hs hh).elim
  have hu := ncard_le_ncard he
  rw [ncard_pair hne] at hu
  omega

theorem triple_label : Label Triple triple := by
  refine ⟨fun _ hf hp => ⟨(hp.count hf).1,by rw [(hp.count hf).2.1]; norm_num⟩,?_,?_⟩
  · intro f hf hm h
    have ht := stable_sign ((continuous_apply (6:Fin 12)).tendsto f) (triple_ne hf hm h)
    filter_upwards [ht] with g hg; simp only [triple,hg]
  intro f g s hs _ he
  simp only [triple,he,mul_pos_iff_of_pos_left hs]

end Chambers.Chart
