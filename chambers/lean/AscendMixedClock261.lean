import AscendMixedTrap261
import AscendFullStack261
import Complete261

/-! Finite pieces of compactified solutions traverse genuine
affine solution arcs after a positive change of time. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles
variable {f : Coeff} {z : ℝ → Space} {a b : ℝ} {S : Set Plane}

theorem local_clock (h : Trajectory f z) (hw : ∀ t, 0<(z t).2) (hab : a≤b) :
    ∃ T : ℝ ≃o ℝ, (field f).ArcODE (affine ∘ z ∘ T.symm) (T a) (T b) := by
  have hc := h.cont.snd
  obtain ⟨t,ht,hh⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  let w := fun s => max (z t).2 (z s).2
  have hv : Speed w := ⟨continuous_const.max hc,_,hw t,fun s => le_max_left _ _⟩
  refine ⟨hv.iso,?_⟩
  intro s hs
  have hp : hv.iso.symm s∈Icc a b := ⟨hv.iso.le_symm_apply.mpr hs.1,hv.iso.symm_apply_le.mpr hs.2⟩
  have he : w (hv.iso.symm s)=(z (hv.iso.symm s)).2 := max_eq_right (hh hp)
  have hd := (h.affine_rate (hw (hv.iso.symm s)).ne').scomp s (hv.backwards s)
  rw [smul_smul,he,inv_mul_cancel₀ (hw _).ne',one_smul,←field_eval] at hd
  exact hd

theorem clock_hit (h : Trajectory f z) (hw : ∀ t, 0<(z t).2) (hab : a<b)
    (hs : ∀ t∈Ioo a b, affine (z t)∉S) : (field f).FirstHit S (affine (z a)) (affine (z b)) := by
  obtain ⟨T,hT⟩ := local_clock h hw hab.le
  have hd := T.strictMono hab
  refine ⟨T b-T a,sub_pos.mpr hd,fun t => affine (z (T.symm (t+T a))),by simp,by simp,?_,?_⟩
  · intro t ht
    have hv : t+T a∈Icc (T a) (T b) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hh := (hT _ hv).scomp t ((hasDerivAt_id' t).add_const (T a))
    simpa only [comp_def,one_smul] using hh
  intro t ht
  have hv : t+T a∈Ioo (T a) (T b) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact hs _ ⟨T.lt_symm_apply.mpr hv.1,T.symm_apply_lt.mpr hv.2⟩

theorem clock_chords (h : Trajectory f z) (hw : ∀ t, 0<(z t).2)
    (ht : (field f).T (1,0)=0) (L : Loop (field f)) (a b : ℝ) :
    affine (z a)∈Perko.Chart.frame.chords L ↔ affine (z b)∈Perko.Chart.frame.chords L := by
  have hv (c d : ℝ) (hc : c≤d) :
      affine (z d)∈Perko.Chart.frame.chords L ↔ affine (z c)∈Perko.Chart.frame.chords L := by
    obtain ⟨T,hT⟩ := local_clock h hw hc
    have hh := Perko.Chart.frame.arc_chords_iff ht L hT ⟨T.monotone hc,le_rfl⟩
    simpa only [comp_apply,OrderIso.symm_apply_apply] using hh
  rcases le_total a b with hab|hab
  · exact (hv _ _ hab).symm
  exact hv _ _ hab

end Chambers.Ascend
