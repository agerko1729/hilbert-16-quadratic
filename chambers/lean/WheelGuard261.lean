import WheelRate261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {p v : Plane} {L : Plane → ℝ}

def NoDrop (f : Coeff) (K : Set Plane) (L : Plane → ℝ) :=
  ∀ z, Trajectory f z → 0 < (z 0).2 → (∀ t, affine (z t) ∈ K) →
    ∀ s t, s < t → 0 < L (affine (z s)) → 0 ≤ L (affine (z t))

def noKnots (f : Coeff) (K : Set Plane) (L : Plane → ℝ) :=
  ∀ p ∈ K, vel f p = 0 → L p ≠ 0

def both (K : Set Plane) (L : Plane → ℝ) :=
  (∃ p ∈ K, L p < 0) ∧ ∃ p ∈ K, 0 < L p

def Returns (f : Coeff) (K : Set Plane) :=
  ∀ L, Continuous L → noKnots f K L → NoDrop f K L → ¬ both K L

def Mark (f : Coeff) (K : Set Plane) (p : Plane) :=
  p ∈ K ∧ ∀ q ∈ K, Ray p q → 0 < spin f q

def passes (f : Coeff) (K : Set Plane) (v : Plane) :=
  ∃ r > (0:ℝ), r • v ∈ K ∧ (0 < spin f (r • v) ∨ vel f (r • v) = 0)

theorem line_mark (h : Rotor f) (hp : p ∈ K) (hn : p ≠ 0) (ha : ang f p = 0) : Mark f K p := by
  refine ⟨hp,?_⟩
  rintro q _ ⟨r,hr,rfl⟩
  rw [h.scale,ha,mul_zero,add_zero]
  exact mul_pos (sq_pos_of_pos hr) (h.rot _ hn)

theorem Mark.pos (ha : Mark f K p) : 0 < spin f p := ha.2 p ha.1 (Ray.refl p)

theorem spin_move (hp : 0 < spin f p) : vel f p ≠ 0 := by
  intro he; simp [spin,wedge,he] at hp

theorem Mark.split (h₀ : (0:Plane) ∉ K) (ha : Mark f K p)
    (hv : v ≠ 0) (hn : ¬ passes f K v) :
    ∃ L, Continuous L ∧ noKnots f K L ∧ (∃ k > 0, matched L p k) ∧
      ∀ q ∈ K, L q = 0 → ∃ k ≠ 0, matched L q k ∧ 0 ≤ k*spin f q := by
  have hp : p ≠ 0 := fun he => h₀ (he ▸ ha.1)
  have hm : ¬Ray p v := by
    intro he
    obtain ⟨s,hs,he'⟩ := he.symm
    exact hn ⟨s,hs,he' ▸ ha.1,.inl (he' ▸ ha.pos)⟩
  obtain ⟨L,hL⟩ := split_any hp hv hm
  have hbad {q : Plane} (hq : q ∈ K) (h : Ray v q) : spin f q ≤ 0 ∧ vel f q ≠ 0 := by
    obtain ⟨r,hr,rfl⟩ := h
    exact ⟨le_of_not_gt fun ht => hn ⟨r,hr,hq,.inl ht⟩,fun ht => hn ⟨r,hr,hq,.inr ht⟩⟩
  refine ⟨L,hL.cont,?_,hL.above p (Ray.refl p),?_⟩
  · intro q hq hz he
    rcases hL.roots q (fun he => h₀ (he ▸ hq)) he with hh|hh
    · exact spin_move (ha.2 q hq hh) hz
    · exact (hbad hq hh.1).2 hz
  · intro q hq hz
    rcases hL.roots q (fun he => h₀ (he ▸ hq)) hz with hh|⟨hh,k,hk,hm⟩
    · obtain ⟨k,hk,hm⟩ := hL.above q hh
      exact ⟨k,hk.ne',hm,(mul_pos hk (ha.2 q hq hh)).le⟩
    · exact ⟨k,hk.ne,hm,mul_nonneg_of_nonpos_of_nonpos hk.le (hbad hq hh).1⟩

theorem Mark.both (ha : Mark f K p) (harc : localArc f K p)
    (hl : ∃ k > 0, matched L p k) : Wheel.both K L := by
  obtain ⟨z,hz,hw,rfl,hq⟩ := harc
  obtain ⟨k,hk,hm⟩ := hl
  have hs := rising_sign ((hm.rate hz hw).deriv.symm ▸ mul_pos hw (mul_pos hk ha.pos)) hm.zero
  obtain ⟨s,hs'⟩ := hs.1.exists
  obtain ⟨t,ht'⟩ := hs.2.exists
  exact ⟨⟨_,hq _,ht'⟩,_,hq _,hs'⟩

theorem of_returns (hr : Rotor f) (hK : IsCompact K) (h₀ : (0:Plane) ∉ K)
    (hm : ∀ p ∈ K, vel f p ≠ 0 → localArc f K p) (hret : Returns f K) (ha : Mark f K p) :
    Guard f K := by
  refine ⟨hr,hK,h₀,hm,?_⟩
  intro v hv
  change passes f K v
  by_contra hn
  obtain ⟨L,hc,hnk,hp,he⟩ := ha.split h₀ hv hn
  apply hret L hc hnk _ (ha.both (hm _ ha.1 (spin_move ha.pos)) hp)
  intro z hz hw hmk s t hst hs
  by_contra! ht
  let u := fun r => L (affine (z r))
  have hu : Continuous u := hc.comp (continuous_iff_continuousAt.mpr
    (fun t => (hz.affine_rate (hz.height_pos hw t).ne').continuousAt))
  apply forbidden_down hu hst hs ht
  intro v hv hzero
  have hw' := hz.height_pos hw v
  obtain ⟨k,hk,hmat,hrate⟩ := he _ (hmk v) hzero
  have hD : deriv u v = (z v).2*(k*spin f (affine (z v))) := (hmat.rate hz hw').deriv
  rcases hrate.eq_or_lt with ht|ht
  · exact .inr ⟨by rw [hD,←ht,mul_zero],hmat.contact hk hr hz hw'
        ((mul_eq_zero.mp ht.symm).resolve_left hk)⟩
  · exact .inl (hD.symm ▸ mul_pos hw' ht)

end Chambers.Wheel
