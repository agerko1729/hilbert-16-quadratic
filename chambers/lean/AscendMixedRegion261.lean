import AscendMixedRate261
import AscendMixedWeight261

/-! Invariance of the upper region to the left of an actual
saddle flight. Its finite frontier consists only of the flight. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {y : ℝ} {a : Plane} {v : Space} {z : ℝ → Space}

def sector := {a : Plane | 0<a.2 ∧ 0<u.span a}
def inside := {v : Space | 0<v.2 ∧ affine v∈u.sector}

theorem sector_open : IsOpen u.sector := by
  refine isOpen_iff_mem_nhds.mpr fun a h => ?_
  exact (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.1)).and
    ((u.span_cont _ h.1).eventually_mem (Ioi_mem_nhds h.2))

theorem span_zero (t : ℝ) : u.span (affine (u.z t))=0 := by
  have h : affine (u.z t)=u.path (u.y t) := by rw [path,u.back]
  rw [u.span_eq _ (u.pos t)]
  change ((u.path (u.y t)).1-(affine (u.z t)).1)*_=0
  rw [←h,sub_self,zero_mul]

theorem sector_limit (ha : a∈closure u.sector) : a∈u.sector ∨ ∃ t, a=affine (u.z t) := by
  have hy : 0≤a.2 := closure_minimal (fun _ h => h.1.le) (isClosed_le continuous_const continuous_snd) ha
  have hd : 0<dip p := div_pos u.good.force (by linarith [u.good.positive])
  obtain ⟨C,hC,hh⟩ := u.tangent_bound
  have hu : 0<a.2 := by
    rcases hy.eq_or_lt with e|e
    swap;exact e
    let P (a : Plane) := C*a.2^2+(off p-a.1)*a.2
    have hp : Continuous P := by unfold P;fun_prop
    have hf : dip p≤P a := by
      refine closure_minimal ?_ (isClosed_le continuous_const hp) ha
      intro x hx
      have hb := mul_le_mul_of_nonneg_right ((abs_le.mp (hh x.2 hx.1)).2) (sq_nonneg x.2)
      have hc := hx.2
      unfold span at hc
      change dip p≤P x
      unfold P
      linarith only [hb,hc]
    simp [P,←e] at hf
    exact (hd.not_ge hf).elim
  have hr : 0≤u.span a := by
    by_contra! hs
    obtain ⟨w,hw,hz⟩ := mem_closure_iff_nhds.mp ha _ ((u.span_cont _ hu).eventually_mem (Iio_mem_nhds hs))
    exact hz.2.not_gt hw
  rcases hr.eq_or_lt with he|he
  swap;exact .inl ⟨hu,he⟩
  rw [u.span_eq a hu] at he
  exact .inr ⟨u.time a.2,Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hu.ne')).symm
    (u.path_y hu).symm⟩

theorem inside_open : IsOpen u.inside := by
  refine isOpen_iff_mem_nhds.mpr fun v h => ?_
  exact (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.1)).and
    ((Wheel.chart_cont h.1).eventually_mem (u.sector_open.mem_nhds h.2))

theorem inside_limit (ha : v∈closure u.inside) (hd : v∈disk) (hw : 0<v.2) :
    v∈u.inside ∨ v∈range u.z := by
  have hp : affine v∈closure u.sector := by
    apply mem_closure_iff_nhds.mpr
    intro S hS
    obtain ⟨w,h,hv⟩ := mem_closure_iff_nhds.mp ha _ ((Wheel.chart_cont hw).eventually_mem hS)
    exact ⟨affine w,h,hv.2⟩
  rcases u.sector_limit hp with hv|⟨t,ht⟩
  · exact .inl ⟨hw,hv⟩
  exact .inr ⟨t,(Lift.up_affine (u.arc.orbit.mem t) (u.inner t)).symm.trans
    ((congrArg Lift.up ht.symm).trans (Lift.up_affine hd hw))⟩

theorem remains (hz : Trajectory (model p) z) {s : ℝ} (hs : z s∈u.inside) :
    ∀ t, z t∈u.inside := by
  have hc : Continuous z := hz.cont
  have ho : IsOpen (z ⁻¹' u.inside) := u.inside_open.preimage hc
  have hh : IsClosed (z ⁻¹' u.inside) := by
    apply isClosed_of_closure_subset
    intro t ht
    have hp : z t∈closure u.inside := closure_minimal (show z ⁻¹' u.inside⊆z ⁻¹' closure u.inside from preimage_mono subset_closure)
      (isClosed_closure.preimage hc) ht
    rcases u.inside_limit hp (hz.mem _) (hz.height_pos hs.1 t) with ha|⟨a,he⟩
    · exact ha
    have h := (u.arc.orbit.shift (a-t)).unique hz (s:=t) (by simpa using he)
    have h₁ := u.span_zero (s+(a-t))
    rw [congrFun h s] at h₁
    exact (hs.2.2.ne' h₁).elim
  have h : z ⁻¹' u.inside=univ := IsClopen.eq_univ ⟨hh,ho⟩ ⟨s,hs⟩
  intro t
  exact show t∈z ⁻¹' u.inside from h.symm ▸ mem_univ t

end Chambers.Bautin.Sky.Flight
