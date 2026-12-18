import SweepWithin261

/-! A strict turn at uncapped stationary directions implies
precompactness of a trapped affine trajectory. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {z : ℝ → Space} {s t : ℝ} {K : Set Plane} {q : Space}

def region (K : Set Plane) := disk ∩ {u | 0 < u.2 ∧ affine u ∈ inner K}
def StrictEnd (f g : Coeff) (K : Set Plane) := ∀ v ≠ 0, ¬reaches K v →
    ang f v = 0 → 0 < wedge (hom g v 0) (hom f v 0)

theorem Sweep.uncapped (h : Sweep g K) (hq : q ∈ closure (region K)) (he : q.2 = 0) :
    ¬ reaches K q.1 := by
  rintro ⟨a,ha,hp⟩
  have hb : (2*a) • q.1 ∈ closure (inner K) := by
    have hc : Continuous (fun u : Space => (2*a) • u.1) := by fun_prop
    have h₀ : Continuous (fun u : Space => (2*a)*u.2) := by fun_prop
    have he' : (2*a)*q.2 < 1 := by simp [he]
    apply mem_closure_iff_nhds.mpr
    intro A hA
    obtain ⟨u,⟨hx,hy⟩,_,hw,hi⟩ := mem_closure_iff_nhds.mp hq _
      (inter_mem (hc.continuousAt.preimage_mem_nhds hA)
        (h₀.continuousAt.eventually_lt continuousAt_const he'))
    have hm : ((2*a)*u.2) • affine u = (2*a) • u.1 := by
      ext <;> simp [affine] <;> field_simp
    exact ⟨(2*a) • u.1,hx,hm ▸ inner_shrink hi ⟨(mul_pos (mul_pos two_pos ha) hw).le,hy.le⟩⟩
  have hno := h.clear_open_chord hb (show (1/2:ℝ) ∈ Ico 0 1 by norm_num)
  rw [smul_smul,show (1/2:ℝ)*(2*a)=a by ring] at hno
  exact hno hp

theorem Sweep.repels (h : Sweep g K) (he : StrictEnd f g K)
    (hz : Trajectory f z) (hw : 0 < (z 0).2) (hi : ∀ t ≥ (0:ℝ), affine (z t) ∈ inner K) :
    ∀ q ∈ omega z, 0 < q.2 := by
  have hd : closure (region K) ⊆ disk := closure_minimal inter_subset_left disk_compact.isClosed
  apply Repulsion.stays (disk_compact.of_isClosed_subset isClosed_closure hd) hd _ hz hw
    fun t ht => subset_closure ⟨hz.mem t,hz.height_pos hw t,hi t ht⟩
  intro q hq hw ha
  have hr := h.uncapped hq hw
  have hu : Affine.sq q.1 = 1 := by simpa [Affine.sq,hw] using (hd hq).1
  have hv : q.1 ≠ 0 := by intro he; simp [Affine.sq,he] at hu
  have hl := (h.covers _ hv).resolve_left hr
  have hh := he _ hv hr ha
  have hd' := radial_root ha
  rw [hu,one_smul,show (q.1,0) = q from Prod.ext rfl hw.symm] at hd'
  rw [hd',wedge_scale₂,wedge_flip] at hh
  exact neg_of_mul_pos_left hh (neg_nonpos.mpr hl)

theorem Sweep.winds_local (h : Sweep g K) (hi : Within f g K) (hu : StrictEnd f g K)
    (hr : Rotor f) (hd : 0 < det f 0) (ht : 0 < tr f 0) (hfin : (zeros g).Finite) :
    ∃ z, Winding f z ∧ shadow z ⊆ closure (inner K) ∧
      ∀ᶠ t in atTop, affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) := by
  obtain ⟨z,hz,hw,hp,hrot,hav⟩ := h.choose_seed hr hfin
  have hm (t : ℝ) (ht : 0 ≤ t) : affine (z t) ∈ inner K ∧ 0 < spin f (affine (z t)) :=
    ⟨h.trap_within hr hi hav hz hw hp ht,h.rotates_within hr hi hav hz hw hp hrot ht⟩
  have hs := h.repels hu hz hw (fun t ht => (hm t ht).1)
  obtain ⟨b,hb,hE⟩ := energy_floor ⟨hr.base,hd,ht⟩ hz hw
  let S := closure (inner K) ∩ {p | 0 ≤ spin f p} ∩ {p | b ≤ Collar.energy f 0 p}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsClosed S := (isClosed_closure.inter
    (isClosed_le continuous_const (spin_cont f))).inter (isClosed_le continuous_const hc)
  have he' : shadow z ⊆ S := by
    apply shadow_sub hS _ hs
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨subset_closure (hm t ht).1,(hm t ht).2.le⟩,hE t ht⟩
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : b ≤ Collar.energy f 0 0 := (he' he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hb.not_ge ht
  have hwind : Winding f z := ⟨hr,hz,hw,hs,h₀,fun _ h => (he' h).1.2⟩
  exact ⟨z,hwind,fun _ h => (he' h).1.1,(eventually_ge_atTop 0).mono hm⟩

end Chambers.Wheel