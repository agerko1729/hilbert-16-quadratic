import AscendMixedMin261
import AscendMixedDecay261

/-! In negative theta the entire negative orbit of every point
of the sector stays in a compact subset of the open sector. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {v : Space} {n m : ℝ} {z : ℝ → Space}

theorem barrier_eq (h : v∈u.inside) :
    Real.exp (u.barrier n v)=u.span (affine v)*v.2^n := by
  rw [barrier,Real.exp_add,Real.exp_log h.2.2,Real.rpow_def_of_pos h.1,mul_comm n]

def cap (M : ℝ) (v : Space) := M*v.1.2^2+(off p*v.2-v.1.1)*v.1.2-dip p*v.2^2

theorem cap_formula (h : v∈u.inside) :
    u.span (affine v)*v.2^2=cap (p:=p) (u.tangent (affine v).2) v := by
  have hw := h.1
  unfold cap span affine
  field_simp

theorem cap_bound (M : ℝ) (h : v∈u.inside) (hm : u.tangent (affine v).2≤M) :
    Real.exp (u.barrier n v)≤cap (p:=p) M v*v.2^(n-2) := by
  rw [u.barrier_eq h]
  have hh : v.2^n=v.2^2*v.2^(n-2) := by
    rw [←Real.rpow_two,←Real.rpow_add h.1]
    congr 1;ring
  rw [hh,←mul_assoc,u.cap_formula h]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.1.le _)
  unfold cap
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg v.1.2)]

def level (n m : ℝ) := {v : Space | v∈disk ∧ v∈u.inside ∧ m≤u.barrier n v}

theorem away (hn : 2<n) (hv : v∈closure (u.level n m)) : v∈u.inside := by
  have hd : v∈disk := closure_minimal (fun _ h => h.1) disk_compact.isClosed hv
  have hs : v∈closure u.inside := closure_mono (fun _ h => h.2.1) hv
  obtain ⟨M,_,hM⟩ := u.tangent_bound
  let P (v : Space) := cap (p:=p) M v*v.2^(n-2)
  have hc : Continuous P := by
    have h : Continuous (fun v : Space => v.2^(n-2)) := by fun_prop (disch:=linarith)
    unfold P cap
    fun_prop
  have hr : Real.exp m≤P v := by
    refine closure_minimal ?_ (isClosed_le continuous_const hc) hv
    intro x hx
    exact (Real.exp_le_exp.mpr hx.2.2).trans (u.cap_bound M hx.2.1
      ((abs_le.mp (hM _ hx.2.1.2.1)).2))
  have hw : 0<v.2 := by
    rcases hd.2.eq_or_lt with he|he
    · rw [show P v=0 by simp [P,←he,Real.zero_rpow (sub_pos.mpr hn).ne']] at hr
      exact ((Real.exp_pos _).not_ge hr).elim
    exact he
  rcases u.inside_limit hs hd hw with h|⟨t,rfl⟩
  · exact h
  let K (v : Space) := u.span (affine v)*v.2^n
  have hK : ContinuousAt K (u.z t) := by
    have hh : ContinuousAt (fun v : Space => v.2^n) (u.z t) := by fun_prop (disch:=linarith)
    exact ((u.span_cont _ (u.pos t)).comp (Wheel.chart_cont hw)).mul hh
  have hneg : K (u.z t)<Real.exp m := by rw [show K (u.z t)=0 by simp [K,u.span_zero]];exact Real.exp_pos _
  obtain ⟨x,hx,hj⟩ := mem_closure_iff_nhds.mp hv _ (hK.eventually_mem (Iio_mem_nhds hneg))
  change u.span (affine x)*x.2^n<Real.exp m at hx
  rw [←u.barrier_eq hj.2.1,Real.exp_lt_exp] at hx
  exact (hx.not_ge hj.2.2).elim

def past (z : ℝ → Space) := closure (z '' Iic 0)

theorem past_subset (hz : Solution (model p) z) : past z⊆disk :=
  closure_minimal (by rintro _ ⟨t,_,rfl⟩;exact hz.mem t) disk_compact.isClosed
theorem compact_past (hz : Solution (model p) z) : IsCompact (past z) :=
  disk_compact.of_isClosed_subset isClosed_closure (past_subset hz)

theorem trapped (hf : (Limit.fixed (model p)).Finite) (ht : p.θ<0)
    (hz : Trajectory (model p) z) (h₀ : z 0∈u.inside) : past z⊆u.inside := by
  obtain ⟨n,hn⟩ := u.weight ht
  obtain ⟨C,hC⟩ := u.cap_rate n
  have hs := u.remains hz h₀
  have hd (t : ℝ) := u.log_rate hz n t (hs t).1 (hs t).2.1 (hs t).2.2
  obtain ⟨m,hm⟩ := Ascend.backwards_min hz.solution hs (fun _ h => u.barrier_cont h)
    hd (fun t => hC _ (hz.mem t) (hs t)) (u.final_decay hf hn)
  have hh : z '' Iic 0⊆u.level n m := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hz.mem t,hs t,hm t ht⟩
  exact fun v hv => u.away hn.high (closure_mono hh hv)

end Chambers.Bautin.Sky.Flight
