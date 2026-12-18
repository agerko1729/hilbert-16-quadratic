import PairsModel261
import DivisorCube261

/-! Arbitrarily close regular marked fields, before and after
translation and positive time normalization. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine
variable {p : Params} {q : Profile} {k : ℕ} {s : ℝ}

def Birth (p : Params) (q : Profile) (k : ℕ) :=
  ∃ᶠ w : Coeff × Plane in 𝓝 (F p,0), w.1 ∈ U ∧ occupied w.1 w.2 ∧ CW w.1 w.2 ∧
    0 < tr w.1 w.2 ∧ Chambers.profile w.1 = q ∧ sizes w.1 w.2 = (↑k,↑k)

theorem birth (hc : Hopf.Clean (F p) 0) (h : Hopf.Steps 1 (k+1) (F p,0))
    (he : Hopf.lifted (F p) = q) : Birth p q (k+1) := by
  have hax : Continuous (fun w : Coeff × Plane => (jac w.1 w.2).2.1) := by unfold jac; fun_prop
  have hm := hc.profile.and (hax.continuousAt.eventually_const_lt (origin p).2.2.2)
  apply ((hc.splitting h).and_eventually hm).mono
  rintro w ⟨⟨hw,hu,hs⟩,hp,hcw⟩
  have ht : 0 < tr w.1 w.2 := by simpa only [mul_one] using hw.2
  have ho := occupied_iff.2 (show (sizes w.1 w.2).2 ≠ 0 by rw [hs]; simp)
  exact ⟨hu,ho,CW.of_focus (occupied_focus ho).2 hcw,ht,(hp hw.1 ht).trans he,hs⟩

theorem Birth.center (h : Birth p q k) (hs : (if q.1 = 1 then 1 else -1) = s) :
    ∃ᶠ w : Coeff × Plane in 𝓝 (F p,0), ∃ y : sourceFields s equalCounts,
      y.val = Affine.center w.1 w.2 ∧ 0 < tr w.1 w.2 ∧ Hopf.row y = (q,↑k,↑k) := by
  apply h.mono
  rintro w ⟨hf,hp,hcw,ht,he,hw⟩
  have hang : angularTag w.1 = q.1 := congrArg Prod.fst he
  have hs' : sigma w.1 = s := by rwa [sigma,hang]
  have hj := center_joined hf ht
  have hn := sizes_center ht
  have hm : Affine.center w.1 w.2 ∈ sourceFields s equalCounts := by
    refine ⟨hj.target_mem,(sigma_joined hj).symm.trans hs',
      center_spec (occupied_focus hp).1 ht,hcw.center ht,?_,?_⟩
    · exact occupied_iff.2 (hn ▸ occupied_iff.1 hp)
    rw [←hn,hw]; rfl
  have hg := profile_eq (mk_eq_of_joined hj.joined_subtype)
  exact ⟨⟨_,hm⟩,rfl,ht,Prod.ext (hg.symm.trans he) (hn.symm.trans hw)⟩

theorem Birth.realizes (h : Birth p q k) (hs : (if q.1 = 1 then 1 else -1) = s) :
    ∃ y : sourceFields s equalCounts, Hopf.row y = (q,↑k,↑k) := by
  obtain ⟨_,y,_,_,he⟩ := (h.center hs).exists
  exact ⟨y,he⟩

theorem pair (hc : Hopf.Clean (F p) 0) (hs : 0 < Hopf.second (F p) 0)
    (he : Hopf.lifted (F p) = q) : Birth p q 2 :=
  birth (k:=1) hc (Hopf.quintic hc.zero hc.trace hc.positive (first p) (by rwa [mul_one])) he

theorem triple (hc : Hopf.Clean (F p) 0) (hs : Hopf.second (F p) 0 = 0)
    (ht : Hopf.third (F p) 0 < 0) (he : Hopf.lifted (F p) = q) : Birth p q 3 :=
  birth (k:=2) hc (Hopf.septic hc.zero hc.trace hc.positive (first p) hs (by rwa [mul_one])) he

end Chambers.Pairs
