import SignSecant261

/-! A finite list of the nonzero equilibria for the secant form.
Shearing the field leaves those points and determinants unchanged. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Double
variable {a b c μ : ℝ} {S P N : Set Plane}

structure Table (f : Coeff) (S P N : Set Plane) : Prop where
  cover : ∀ u, vel f u = 0 → u = 0 ∨ u ∈ S ∨ u ∈ P ∨ u ∈ N
  saddles : ∀ u ∈ S, vel f u = 0 ∧ det f u < 0
  sources : ∀ u ∈ P, vel f u = 0 ∧ 0 < det f u ∧ 0 < tr f u
  sinks : ∀ u ∈ N, vel f u = 0 ∧ 0 < det f u ∧ tr f u < 0

abbrev Params := ℝ × ℝ × ℝ × ℝ

def fieldAt (w : Params) := secant w.1 w.2.1 w.2.2.1 w.2.2.2
def tilted (w : Params) := shear w.1 w.2.1 w.2.2.1 w.2.2.2
def first (w : Params) := w.2.2.2*(1+w.2.2.1) + w.2.1*(w.1-2*w.2.2.1)

structure Clean (w : Params) (q : Profile) : Prop where
  inf : ¬badInfinity (fieldAt w)
  table : ∃ S P N, Table (fieldAt w) S P N ∧
    (angularTag (fieldAt w),S.ncard,P.ncard+1,N.ncard) = q
  focal : first w < 0
  certify : ∃ C : Dulac.Certificate (fieldAt w), leadingTag (fieldAt w) ≠ 2 ∨ -3 ≤ C.beta

theorem no_other (hd : (μ+b)^2 < 4*(1-a)*c) {r : ℝ} (h : poly a b c μ r = 0) : False := by
  apply Binary.no_zero_of_definite hd (x:=r) (.inr one_ne_zero)
  simpa [Binary.quad,poly] using h

theorem two_other {v w : ℝ} (hn : 1-a ≠ 0)
    (hu : μ+b = -(1-a)*(v+w)) (hv : c=(1-a)*v*w)
    {r : ℝ} (h : poly a b c μ r = 0) : r = v ∨ r = w := by
  rw [poly,hu,hv] at h
  have he : (1-a) * ((r-v)*(r-w))=0 := by linear_combination h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).imp sub_eq_zero.mp sub_eq_zero.mp

namespace Table
variable (h : Table (secant a b c μ) S P N)
include h

theorem simple : SimpleZeros (secant a b c μ) := by
  intro p hp
  rcases h.cover p hp with he|he|he|he
  · rw [he,(origin _ _ _ _).2.2]; norm_num
  · exact (h.saddles _ he).2.ne
  · exact (h.sources _ he).2.1.ne'
  · exact (h.sinks _ he).2.1.ne'

theorem persists (hi : ¬badInfinity (secant a b c μ)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Table (shear a b c μ t) S P N := by
  have hf := Zeros.finite (leading_of_good_infinity hi) h.simple
  have ht (u : Plane) : Tendsto (fun t => tr (shear a b c μ t) u)
      (𝓝 0) (𝓝 (tr (secant a b c μ) u)) := by
    rw [← shear_zero]
    exact (Zeros.tr_continuous.comp ((continuous_shear _ _ _ _).prodMk continuous_const)).tendsto 0
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ P, 0 < tr (shear a b c μ t) u := by
    apply (hf.subset (fun u hu => (h.sources u hu).1)).eventually_all.mpr
    exact fun u hu => (ht u).eventually (eventually_gt_nhds (h.sources u hu).2.2)
  have hw : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ N, tr (shear a b c μ t) u < 0 := by
    apply (hf.subset (fun u hu => (h.sinks u hu).1)).eventually_all.mpr
    exact fun u hu => (ht u).eventually (eventually_lt_nhds (h.sinks u hu).2.2)
  filter_upwards [hv,hw] with t hv hw
  constructor <;> simp only [shear_fixed,shear_det]
  · exact h.cover
  · exact h.saddles
  · exact fun u hu => ⟨(h.sources u hu).1,(h.sources u hu).2.1,hv _ hu⟩
  · exact fun u hu => ⟨(h.sinks u hu).1,(h.sinks u hu).2.1,hw _ hu⟩

end Table

def attracting (q : Profile) : Profile := (q.1,q.2.1,q.2.2.1-1,q.2.2.2+1)

theorem zero_data (a b c μ t : ℝ) : vel (shear a b c μ t) 0 = 0 ∧
    det (shear a b c μ t) 0 = 1 ∧ tr (shear a b c μ t) 0 = t := by
  rw [shear_fixed,shear_det,shear_trace]
  simp [origin]

theorem Clean.near {q : Profile} (h : Clean (a,b,c,μ) q) :
    ∀ᶠ t in 𝓝 (0:ℝ), (0 < t → profile (shear a b c μ t) = q) ∧
      (t < 0 → profile (shear a b c μ t) = attracting q) := by
  obtain ⟨S,P,N,h',rfl⟩ := h.table
  change Table (secant a b c μ) S P N at h'
  have hp : (0:Plane) ∉ P := by
    intro hh
    have he := (h'.sources 0 hh).2.2
    rw [(origin _ _ _ _).2.1] at he
    exact he.false
  have hn : (0:Plane) ∉ N := by
    intro hh
    have he := (h'.sinks 0 hh).2.2
    rw [(origin _ _ _ _).2.1] at he
    exact he.false
  have hi : ¬badInfinity (secant a b c μ) := h.inf
  have hf := Zeros.finite (leading_of_good_infinity hi) h'.simple
  have hp' : P.Finite := hf.subset (fun u hu => (h'.sources u hu).1)
  have hn' : N.Finite := hf.subset (fun u hu => (h'.sinks u hu).1)
  have he : Tendsto (shear a b c μ) (𝓝 0) (𝓝 (secant a b c μ)) := by
    rw [← shear_zero]
    exact (continuous_shear _ _ _ _).tendsto _
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), angularTag (shear a b c μ t) = angularTag (secant a b c μ) := by
    have hd := (continuous_delta.tendsto _).comp he
    change ∀ᶠ t in 𝓝 (0:ℝ), (if 0 < delta (shear a b c μ t) then 3 else 1) =
      (if 0 < delta (secant a b c μ) then 3 else 1)
    rcases lt_or_gt_of_ne ((infinity_regular_iff _).mp hi).2 with hh|hh
    · filter_upwards [hd.eventually (eventually_lt_nhds hh)] with t h
      simp [show ¬0 < delta (shear a b c μ t) from h.not_gt,hh.not_gt]
    · filter_upwards [hd.eventually (eventually_gt_nhds hh)] with t h
      simp [show 0 < delta (shear a b c μ t) from h,hh]
  filter_upwards [ha,h'.persists hi] with t ha hs
  obtain ⟨hv,hd,ht⟩ := zero_data a b c μ t
  constructor
  · intro hg
    have H : Spec _ S (insert 0 P) N := ⟨by
        intro u hu; have := hs.cover u hu; simp only [mem_insert_iff]; tauto,
      hs.saddles,by
        rintro x (rfl | h)
        · exact ⟨hv,hd.symm ▸ zero_lt_one,ht.symm ▸ hg⟩
        · exact hs.sources _ h,hs.sinks⟩
    rw [profile,ha,H.counts,ncard_insert_of_notMem hp hp']
    rfl
  · intro hg
    have H : Spec _ S P (insert 0 N) := ⟨by
        intro u hu; have := hs.cover u hu; simp only [mem_insert_iff]; tauto,
      hs.saddles,hs.sources,by
        rintro x (rfl | h)
        · exact ⟨hv,hd.symm ▸ zero_lt_one,ht.symm ▸ hg⟩
        · exact hs.sinks _ h⟩
    rw [profile,ha,H.counts,ncard_insert_of_notMem hn hn']
    simp [attracting,fieldAt]

end Chambers.Double
