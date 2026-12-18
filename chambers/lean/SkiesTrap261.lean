import SkiesTilt261
import TraceBound261
import BinestCircle261

/-! A smoothly transported trapping disk. The coordinate change
need only be defined on an open neighborhood of the disk. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Transfer
open Chambers.Affine Wheel Lift
variable {f g : Coeff} {K A S : Set Plane} {φ : Plane → Plane} {z : ℝ → Space} {s t : ℝ}

structure Moves (g f : Coeff) (φ : Plane → Plane) (A S K : Set Plane) : Prop where
  wide : IsOpen A
  base : 0 ∈ A
  fixed : φ 0 = 0
  cont : ContinuousAt φ 0
  safe : IsCompact S
  sub : S ⊆ A
  disk : ∀ x∈A, φ x∈closure (inner K) → x∈S
  smooth : ∀ z, Trajectory g z → ∀ t, 0<(z t).2 → affine (z t)∈A →
    DifferentiableAt ℝ (φ ∘ affine ∘ z) t ∧ ContinuousAt (deriv (φ ∘ affine ∘ z)) t
  order : ∀ z, Trajectory g z → ∀ t, 0<(z t).2 → affine (z t)∈S →
    0≤wedge (vel f (φ (affine (z t)))) (deriv (φ ∘ affine ∘ z) t)

theorem Moves.trap (m : Moves g f φ A S K) (hk : Guard f K) (hmov : ∀p∈K,vel f p≠0)
    (hz : Trajectory g z) (hw : 0 < (z s).2) (hy : affine (z s) ∈ A)
    (hp : φ (affine (z s)) ∈ inner K) (hst : s ≤ t) : affine (z t) ∈ S := by
  let q := φ ∘ affine ∘ z
  let H := {u | affine (z u) ∈ A ∧ q u ∈ inner K}
  have hnear (u : ℝ) (hu : affine (z u)∈A) : ∀ᶠv in 𝓝 u, affine (z v)∈A :=
    (hz.affine_rate (hz.height_pos hw u).ne').continuousAt.eventually_mem (m.wide.mem_nhds hu)
  have hA : IsOpen H := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hy,hi⟩
    exact (hnear u hy).and ((m.smooth z hz u (hz.height_pos hw u) hy).1.continuousAt.preimage_mem_nhds
      ((inner_open hk.finiteSize.isClosed).mem_nhds hi))
  have hin (t : ℝ) (ht : t ∈ H) : affine (z t) ∈ S := m.disk _ ht.1 (subset_closure ht.2)
  apply hin
  by_contra ht
  obtain ⟨v,⟨hv,he⟩,hm⟩ := (isCompact_Icc.inter_right hA.isClosed_compl).exists_isLeast
    (show (Icc s t ∩ Hᶜ).Nonempty from ⟨t,⟨hst,le_rfl⟩,ht⟩)
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl;exact he ⟨hy,hp⟩)
  have hpre (u : ℝ) (hu : u ∈ Ico s v) : u ∈ H := by
    by_contra ht;exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hj : ∀ᶠ u in 𝓝[<] v, u ∈ H := (show ∀ᶠ u in 𝓝[<] v, u ∈ Ioo s v from Ioo_mem_nhdsLT hs).mono fun u hu => hpre _ ⟨hu.1.le,hu.2⟩
  have hw' := hz.height_pos hw v
  have ht : affine (z v)∈S := m.safe.isClosed.mem_of_tendsto
    ((hz.affine_rate hw'.ne').continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hj.mono hin)
  have hy' := m.sub ht
  have hd : q v ∈ closure (inner K) := isClosed_closure.mem_of_tendsto
    ((m.smooth z hz v hw' hy').1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hj.mono fun _ h => subset_closure h.2)
  have hq := (hk.closure_cases hd).resolve_left fun hi => he ⟨hy',hi⟩
  have hn := hmov _ hq.1
  let B : Face := ⟨q v,hk.nonzero hq.1⟩
  apply B.no_touch (q:=q) hk.toRotor rfl ((hk.moving hq).resolve_right hn) (hk.through _ hq.1 hn) hs
    (fun u hu => (hpre _ hu).2)
  · filter_upwards [hnear _ hy'] with u hu
    exact m.smooth z hz u (hz.height_pos hw u) hu
  intro u hu
  apply m.order z hz u (hz.height_pos hw u)
  rcases hu.2.eq_or_lt with rfl|h'
  · exact ht
  exact hin _ (hpre _ ⟨hu.1,h'⟩)

theorem Moves.orbit (m : Moves g f φ A S K) (h : Guard f K) (hmov : ∀p∈K,vel f p≠0)
    (hg : Rotor g) (hfin : (zeros g).Finite) (hd : 0<det g 0) (hp : 0<tr g 0)
    (hv : ∀p∈S,p≠0 → spin g p≤0 → p.2≠0 ∧ (vel g p).2≠0) :
    ∃G,(field g).PeriodicOrbit G ∧ G⊆S := by
  have hh : ∀ᶠp in 𝓝[≠] (0:Plane),p∈A ∧ φ p∈inner K :=
    ((show ∀ᶠp in 𝓝 (0:Plane),p∈A from m.wide.mem_nhds m.base).and
      (m.cont.eventually_mem ((inner_open h.finiteSize.isClosed).mem_nhds (m.fixed.symm ▸ h.origin)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨p,⟨ha,hp'⟩,hne⟩ := (hh.and eventually_mem_nhdsWithin).exists
  obtain ⟨z,hz,hz'⟩ := Solution.complete g (up_disk p)
  have hw : 0<(z 0).2 := by rw [hz];exact up_pos _
  have he : affine (z 0)=p := by rw [hz,affine_up]
  have hm : compact g (z 0)≠0 := by
    intro ht
    have he' := (finite_zero hw.ne' ht).2
    rw [he] at he'
    exact (hv _ (m.disk _ ha (subset_closure hp')) hne (by simp [spin,he',wedge])).2 (by rw [he'];rfl)
  have ht := hz'.trajectory hm
  refine compact_forces hg hfin hd hp m.safe hv ht hw ?_
  filter_upwards [eventually_ge_atTop 0] with t ht'
  exact m.trap h hmov ht hw (by rwa [he]) (by rwa [he]) ht'

end Chambers.Skies.Transfer