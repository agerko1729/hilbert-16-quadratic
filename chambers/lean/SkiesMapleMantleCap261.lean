import SkiesMapleMantle261

/-! Endpoints and compact sublevels of a lower comparison graph. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Mantle
open FourCycles (Params)
open Flight (weighed)
variable {p : Params} (u : Mantle p) {v : Space} {n : ℝ}
variable {ι : Type*} {l : Filter ι} {z : ι → Space}

theorem term_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |u.term y|≤C := by
  obtain ⟨A,hA,ha⟩ := u.tangent_bound
  obtain ⟨B,hB,hb⟩ := u.ratio_bound
  refine ⟨1+|p.k| *A+B,by positivity,?_⟩
  intro y hy
  unfold term
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (hb _ hy))
  rw [abs_one,abs_mul]
  gcongr
  exact ha _ hy

theorem term_high : Tendsto u.term atTop (𝓝 (1-p.k*u.s)) := by
  have h := ((u.end_high.const_mul p.k).const_sub 1).sub u.ratioTerm_high
  rw [sub_zero] at h
  exact h
def limitRate (n : ℝ) (v : Space) :=
    (1+p.q)*v.1.1+(1-p.k*u.s)*v.1.2-n*radial (model p) v

theorem boundary_rate (hz : Tendsto z l (𝓝 v)) (hw : v.2=0) (hy : 0≤v.1.2)
    (hh : ∀ᶠ i in l, 0<(z i).2 ∧ 0<(affine (z i)).2) :
    Tendsto (u.dlog n ∘ z) l (𝓝 (u.limitRate n v)) := by
  have h₁ := (continuous_fst.fst.continuousAt.tendsto.comp hz).const_mul (1+p.q)
  have h₂ := weighed u.term_high u.term_bound hz hw hy hh
  have h₃ := (continuous_snd.continuousAt.tendsto.comp hz).const_mul (1-p.A+p.q*off p)
  have h₄ := (((show Continuous (radial (model p)) by unfold radial hom;fun_prop).tendsto _).comp hz).const_mul n
  have hv := (((h₁.add h₂).add h₃).sub h₄)
  rw [hw,mul_zero,add_zero] at hv
  exact hv

theorem le_rate (hs : v∈u.inside) : u.dlog n v≤u.rate n v :=
  by
    unfold rate
    have he := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs.1.le hs.2.1.le) (u.neg hs.2.1).le) hs.2.2.le
    linarith only [he]

theorem inside_cap (h : v∈u.inside) : 0<v.1.2 ∧ v.1.1≤u.tangent (affine v).2*v.1.2+off p*v.2 := by
  obtain ⟨hw,hy,hs⟩ := h
  have hd : 0<dip p := div_pos u.region.g_pos (by linarith [u.region.left])
  have hb : (affine v).1≤u.tangent (affine v).2*(affine v).2+off p := by
    unfold span at hs
    apply le_of_mul_le_mul_right _ hy
    linarith only [hs,hd]
  change v.1.1/v.2≤u.tangent (affine v).2*(v.1.2/v.2)+off p at hb
  rw [div_le_iff₀ hw,add_mul,mul_assoc,div_mul_cancel₀ _ hw.ne'] at hb
  exact ⟨(div_pos_iff_of_pos_right hw).mp hy,hb⟩

theorem limit_cap (hv : v∈closure u.inside) (hw : v.2=0) :
    0≤v.1.2 ∧ v.1.1≤u.s*v.1.2 := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have hh := fun n => u.inside_cap (hz n)
  have hy := ge_of_tendsto (continuous_fst.snd.continuousAt.tendsto.comp ht)
    (Eventually.of_forall fun n => (hh n).1.le)
  have hr := (weighed u.end_high u.tangent_bound ht hw hy
    (Eventually.of_forall (fun n => ⟨(hz n).1,(hz n).2.1⟩))).add
    ((continuous_snd.continuousAt.tendsto.comp ht).const_mul (off p))
  rw [hw,mul_zero,add_zero] at hr
  exact ⟨hy,le_of_tendsto_of_tendsto (continuous_fst.fst.continuousAt.tendsto.comp ht) hr
    (Eventually.of_forall fun n => (hh n).2)⟩

theorem fixed_cap (hv : v∈closure u.inside) (hw : v.2=0) (hd : v∈disk)
    (he : compact (model p) v=0) : v=west ∨ 0<u.limitRate 2 v := by
  obtain ⟨hy,hr⟩ := u.limit_cap hv hw
  rcases hy.eq_or_lt with e|hy
  · rcases yaxis v hd hw e.symm with he|rfl
    · exact .inl he
    norm_num [east] at hr
  right
  have hz := congrArg (fun t : Space => t.1.2) he
  have hz' : radial (model p) v=v.1.1 := by
    apply mul_right_cancel₀ hy.ne'
    simp [compact,hom,model,hw] at hz
    exact (sub_eq_zero.mp hz).symm
  have hk : 0<p.k := sub_pos.mpr u.region.right
  have hn := mul_le_mul_of_nonneg_left hr hk.le
  have hv := mul_pos (sub_pos.mpr u.small) hy
  unfold limitRate
  rw [hz']
  unfold Params.k at hn hv ⊢
  linarith only [hn,hv]

end Chambers.Bautin.Sky.Mantle

namespace Chambers.Bautin.Sky.Mantle
open FourCycles (Params)
open Flight (past)
variable {p : Params} (u : Mantle p) {v : Space} {n m : ℝ} {z : ℝ → Space}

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

end Chambers.Bautin.Sky.Mantle
