import AscendFenceRate261

/-! A strict comparison graph can only be crossed outward,
hence bounds the entire past. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Fence
open FourCycles (Params)
variable {p : Params} (u : Fence p) {y : ℝ} {a : Plane} {v : Space} {z : ℝ → Space}

def sector := {a : Plane | 0<a.2 ∧ 0<u.span a}
def inside := {v : Space | 0<v.2 ∧ affine v∈u.sector}

theorem sector_open : IsOpen u.sector := by
  refine isOpen_iff_mem_nhds.mpr fun a h => ?_
  exact (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.1)).and
    ((u.span_cont _ h.1).eventually_mem (Ioi_mem_nhds h.2))

theorem sector_limit (ha : a∈closure u.sector) : 0<a.2 ∧ 0≤u.span a := by
  have hy : 0≤a.2 := closure_minimal (fun _ h => h.1.le) (isClosed_le continuous_const continuous_snd) ha
  have hd : 0<dip p := div_pos u.region.g_pos (by linarith [u.region.left])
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
  exact ⟨hu,hr⟩

theorem inside_open : IsOpen u.inside := by
  refine isOpen_iff_mem_nhds.mpr fun v h => ?_
  exact (continuousAt_snd.eventually_mem (Ioi_mem_nhds h.1)).and
    ((Wheel.chart_cont h.1).eventually_mem (u.sector_open.mem_nhds h.2))

theorem inside_limit (ha : v∈closure u.inside) (hw : 0<v.2) :
    0<(affine v).2 ∧ 0≤u.span (affine v) := by
  have hp : affine v∈closure u.sector := by
    apply mem_closure_iff_nhds.mpr
    intro S hS
    obtain ⟨w,h,hv⟩ := mem_closure_iff_nhds.mp ha _ ((Wheel.chart_cont hw).eventually_mem hS)
    exact ⟨affine w,h,hv.2⟩
  exact u.sector_limit hp

theorem leaves (hz : Solution (model p) z) {s : ℝ}
    (hw : 0<(z s).2) (hc : z s∈closure u.inside) (hn : z s∉u.inside) :
    ∀ᶠ t in 𝓝[>] s, z t∉closure u.inside := by
  obtain ⟨hy,he⟩ := u.inside_limit hc hw
  have hh : u.span (affine (z s))=0 := le_antisymm (le_of_not_gt (fun h => hn ⟨hw,hy,h⟩)) he
  have hr := u.pos hy
  have hv : compact (model p) (z s)≠0 := by
    intro h
    have hd := u.cofactor _ hy
    rw [(finite_zero hw.ne' h).2,hh] at hd
    simp only [Prod.snd_zero,Prod.fst_zero,mul_zero,zero_sub,neg_zero] at hd
    linarith only [hd,mul_pos hy hr]
  have ht := hz.trajectory hv
  have hd := u.span_rate ht s hw hy
  have hf := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => -u.span (affine (z t)))
    (by rw [hd.fun_neg.deriv,hh];simp only [mul_zero,zero_sub,neg_neg];exact mul_pos (mul_pos hw hy) hr)
    (by rw [hh,neg_zero])
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t he ht' hc
  have hp := (u.inside_limit hc (ht.height_pos hw t)).2
  exact (neg_pos.mp (sign_eq_one_iff.mp (he.trans (sign_pos (sub_pos.mpr ht'))))).not_ge hp

theorem remains (hz : Trajectory (model p) z) {s t : ℝ} (hs : z s∈u.inside) (ht : t≤s) :
    z t∈u.inside := by
  by_contra hn
  let S := Icc t s ∩ (z ⁻¹' u.inside)ᶜ
  have hc : IsCompact S := isCompact_Icc.inter_right (u.inside_open.preimage hz.cont).isClosed_compl
  obtain ⟨a,⟨ha,hz'⟩,hm⟩ := hc.exists_isMaxOn ⟨t,⟨le_rfl,ht⟩,hn⟩ continuous_id.continuousOn
  have hlt : a<s := lt_of_le_of_ne ha.2 (fun h => hz' (h.symm ▸ hs))
  have hgood : ∀ᶠ b in 𝓝[>] a, z b∈u.inside := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with b hb
    by_contra hn
    exact hb.1.not_ge (hm ⟨⟨ha.1.trans hb.1.le,hb.2.le⟩,hn⟩)
  have hv := mem_closure_of_tendsto (hz.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hgood
  obtain ⟨b,h₁,h₂⟩ := (hgood.and (u.leaves hz.solution (hz.height_pos hs.1 a) hv hz')).exists
  exact h₂ (subset_closure h₁)

end Chambers.Bautin.Sky.Fence
