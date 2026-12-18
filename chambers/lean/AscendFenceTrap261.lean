import AscendFenceDecay261

/-! Backward compactness behind a strict comparison graph. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Fence
open FourCycles (Params)
open Flight (past)
variable {p : Params} (u : Fence p) {v : Space} {n m : ℝ} {z : ℝ → Space}

theorem barrier_eq (h : v∈u.inside) :
    Real.exp (u.barrier n v)=u.span (affine v)*v.2^n := by
  rw [barrier,Real.exp_add,Real.exp_log h.2.2,Real.rpow_def_of_pos h.1,mul_comm n]

theorem cap_formula (h : v∈u.inside) :
    u.span (affine v)*v.2^2=Flight.cap (p:=p) (u.tangent (affine v).2) v := by
  have hw := h.1
  unfold Flight.cap span affine
  field_simp

theorem cap_bound (M : ℝ) (h : v∈u.inside) (hm : u.tangent (affine v).2≤M) :
    Real.exp (u.barrier n v)≤Flight.cap (p:=p) M v*v.2^(n-2) := by
  rw [u.barrier_eq h]
  have hh : v.2^n=v.2^2*v.2^(n-2) := by
    rw [←Real.rpow_two,←Real.rpow_add h.1]
    congr 1;ring
  rw [hh,←mul_assoc,u.cap_formula h]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.1.le _)
  unfold Flight.cap
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg v.1.2)]

def level (n m : ℝ) := {v : Space | v∈disk ∧ v∈u.inside ∧ m≤u.barrier n v}

theorem away (hn : 2<n) (hv : v∈closure (u.level n m)) : v∈u.inside := by
  have hd : v∈disk := closure_minimal (fun _ h => h.1) disk_compact.isClosed hv
  have hs : v∈closure u.inside := closure_mono (fun _ h => h.2.1) hv
  obtain ⟨M,_,hM⟩ := u.tangent_bound
  let P (v : Space) := Flight.cap (p:=p) M v*v.2^(n-2)
  have hc : Continuous P := by
    have h : Continuous (fun v : Space => v.2^(n-2)) := by fun_prop (disch:=linarith)
    unfold P Flight.cap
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

  obtain ⟨hy,hh⟩ := u.inside_limit hs hw
  rcases hh.eq_or_lt with e|h
  swap
  · exact ⟨hw,hy,h⟩
  let K (v : Space) := u.span (affine v)*v.2^n
  have hK : ContinuousAt K v := by
    have hh : ContinuousAt (fun v : Space => v.2^n) v := by fun_prop (disch:=linarith)
    exact ((u.span_cont _ hy).comp (Wheel.chart_cont hw)).mul hh
  have hneg : K v<Real.exp m := by rw [show K v=0 by simp [K,←e]];exact Real.exp_pos _
  obtain ⟨x,hx,hj⟩ := mem_closure_iff_nhds.mp hv _ (hK.eventually_mem (Iio_mem_nhds hneg))
  change u.span (affine x)*x.2^n<Real.exp m at hx
  rw [←u.barrier_eq hj.2.1,Real.exp_lt_exp] at hx
  exact (hx.not_ge hj.2.2).elim

theorem trapped (hf : (Limit.fixed (model p)).Finite)
    (hz : Trajectory (model p) z) (h₀ : z 0∈u.inside) : past z⊆u.inside := by
  obtain ⟨n,hn⟩ := u.arc.weight (u.theta_eq ▸ u.region.theta)
  obtain ⟨C,hC⟩ := u.cap_rate n
  have hs (t : ℝ) (ht : t≤0) := u.remains hz h₀ ht
  have hd (t : ℝ) (ht : t≤0) := u.log_rate hz n t (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2
  have hbound (t : ℝ) (ht : t≤0) : u.rate n (z t)≤C :=
    (u.rate_le (hs t ht)).trans (hC _ (hz.mem t) (hs t ht))
  have hneg (x : ℝ → Space) (hx : Solution (model p) x) (hc : ∀ t, x t∈closure u.inside)
      (h₀ : x 0∉u.inside) : ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
      (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈u.inside → u.rate n v≤d) := by
    obtain ⟨V,a,d,hV,h₁,h₂,h₃,h₄⟩ := u.final_decay hf hn x hx hc h₀
    exact ⟨V,a,d,hV,h₁,h₂,h₃,fun v hv hg => (u.rate_le hg).trans (h₄ v hv hg)⟩
  obtain ⟨m,hm⟩ := Ascend.past_floor hz.solution hs (fun _ h => u.barrier_cont h) hd hbound hneg
  have hh : z '' Iic 0⊆u.level n m := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hz.mem t,hs t ht,hm t ht⟩
  exact fun v hv => u.away hn.high (closure_mono hh hv)

end Chambers.Bautin.Sky.Fence
