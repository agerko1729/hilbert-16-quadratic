import WallMark261
import WallMore261

open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Wall
open Chambers.Affine Chambers.Sector
variable {f : Coeff} {m a : Plane} {s d : ℝ} {n : ℕ}

def visible (n : ℕ) (i : Bool) : Prop := i = false ∨ n = 3

theorem birth (h : Hopf.Clean f m) (hu : Hopf.Local f m d) (hd : d < 0)
    (ha : 0 < (jac f m).2.1) (hq : Hopf.lifted f = (n,2,2,0))
    (hσ : Double.sign (n,2,2,0) = s) (hp : a ∈ Zeros.sources f)
    (ht : ∀ i, visible n i → stable i (f,m,a,a)) :
    ∃ x : sourceFields s equalCounts, Hopf.row x = ((n,2,2,0),1,1) ∧
      ∀ i, visible n i → (mark i x ↔ test i (f,m,a,a)) := by
  have ha' : a ≠ m := fun he => hp.2.2.ne' (he.symm ▸ h.trace)
  have only : ∀ u ∈ Zeros.sources f, u = a := by
    have hk : (Zeros.sources f).ncard + 1 = 2 := congrArg (fun r : Profile => r.2.2.1) hq
    obtain ⟨u,hu⟩ := ncard_eq_one.mp (show (Zeros.sources f).ncard = 1 by omega)
    rw [hu] at hp ⊢
    exact fun v hv => (mem_singleton_iff.mp hv).trans (mem_singleton_iff.mp hp).symm
  have he (i : Bool) : detects (test i) f m ↔ test i (f,m,a,a) := by
    constructor
    · rintro ⟨u,hu,v,_,_,_,hv⟩
      have he := only u ⟨hu,hv.1⟩
      subst u
      exact hv
    exact fun hi => ⟨a,hp.1,a,hp.1,ha',ha',hi⟩
  let P := fun g p => ∀ i, visible n i → (detects (test i) g p ↔ test i (f,m,a,a))
  have hi (i) (hv : visible n i) :
      ∀ᶠ x : Coeff × Plane in 𝓝 (f,m), vel x.1 x.2 = 0 →
        (detects (test i) x.1 x.2 ↔ test i (f,m,a,a)) := by
    rw [←he]
    apply persists h.infinite h.simple h.zero
    intro u hu v _ hn _
    apply stable_at i h.infinite (h.simple u hu) (fun hd he => hn (h.only u hu hd he))
    intro hh
    have he := only u ⟨hu,hh⟩
    subst u
    exact ht i hv
  have hi' : ∀ᶠ x : Coeff × Plane in 𝓝 (f,m), vel x.1 x.2 = 0 → 0 < tr x.1 x.2 → P x.1 x.2 := by
    filter_upwards [(Set.toFinite {i | visible n i}).eventually_all.mpr hi] with x hx hz _ i hv
    exact hx i hv hz
  obtain ⟨x,hx,hp'⟩ := marked h hu hd ha hi' (fun _ _ h he i hv => (centered i h).trans (he i hv)) hq hσ
  have hs : (Zeros.saddles x).ncard = 2 := congrArg (fun r => r.1.2.1) hx
  refine ⟨x,hx,fun i hv => ?_⟩
  simpa only [mark,hs,true_and,eq_self] using hp' i hv

def arg (f : Coeff) : Pairing := (f,0,(1,0),(1,0))
def result (s : ℝ) (n : ℕ) (j k : Bool) :=
  ∃ x : sourceFields s equalCounts, Hopf.row x = ((n,2,2,0),1,1) ∧
    (mark false x ↔ j = true) ∧ (n = 3 → (mark true x ↔ k = true))

theorem earned (h : Hopf.Clean f 0) (hu : Hopf.Local f 0 d) (hd : d < 0) (ha : 0 < (jac f 0).2.1)
    (hq : Hopf.lifted f = (n,2,2,0)) (hσ : Double.sign (n,2,2,0) = s)
    (hp : (1,0) ∈ Zeros.sources f) {j k : Bool}
    (h₁ : image (arg f) ≠ 0) (h₂ : 0 < image (arg f) ↔ j=true)
    (h₃ : n=3 → stable true (arg f) ∧ (rise (arg f) ↔ k=true)) : result s n j k := by
  have hst (i : Bool) (hi : visible n i) : stable i (arg f) := by
    cases i
    · exact h₁
    exact (h₃ (hi.resolve_left (by decide))).1
  obtain ⟨x,hx,hx'⟩ := birth h hu hd ha hq hσ hp hst
  have hact : active (arg f) := hp.2
  refine ⟨x,hx,(hx' false (.inl rfl)).trans ?_,fun hn => (hx' true (.inr hn)).trans ?_⟩
  · exact (and_iff_right hact).trans h₂
  exact (and_iff_right hact).trans (h₃ hn).2

theorem first_image (a b c μ : ℝ) : image (arg (Double.secant a b c μ)) = b := by
  simp [image,arg,ang,hom,Double.secant,jac,act]

theorem sec {a b c μ : ℝ} (h : Double.Clean (a,b,c,μ) (n,2,2,0))
    (hσ : Double.sign (n,2,2,0) = s) (ha : 1 < a) (hm : 0 < μ)
    {j k : Bool} (hb : b ≠ 0) (hj : 0 < b ↔ j = true)
    (hk : n = 3 → stable true (arg (Double.secant a b c μ)) ∧
      (rise (arg (Double.secant a b c μ)) ↔ k = true)) : result s n j k := by
  obtain ⟨hv,ht,hd⟩ := Double.other a b c μ
  exact earned h.clean (Hopf.secant h.focal.ne) h.focal (by simp [jac,Double.secant]) h.lifted hσ
    ⟨hv,hd.symm ▸ sub_pos.mpr ha,ht.symm ▸ hm⟩ (by rw [first_image]; exact hb)
    (by rw [first_image]; exact hj) hk

end Chambers.Wall
