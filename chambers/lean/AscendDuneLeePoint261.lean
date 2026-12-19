import AscendDuneLeeCap261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Lee
open FourCycles (Params)
variable {p:Params} (u:Lee p) {v:Space} {z:ℝ→Space}

theorem drops (hv : v∈closure u.inside) (hw : v.2=0) (hd : v∈disk)
    (he : compact (model p) v=0) : ∃n,2<n ∧ u.limitRate n v<0 := by
  obtain ⟨hy,hr⟩:=u.limit_cap hv hw
  rcases hy.eq_or_lt with hh|hy
  · rcases yaxis v hd hw hh.symm with rfl|rfl
    swap;norm_num [east] at hr
    have ht:u.limitRate 2 west<0:=by
      simp [limitRate,radial,hom,model,west];linarith only [u.region.right]
    have hc:Continuous (fun n=>u.limitRate n west):=by unfold limitRate;fun_prop
    exact (eventually_mem_nhdsWithin.and ((hc.continuousAt.eventually (Iio_mem_nhds ht)).filter_mono
      (show 𝓝[>] (2:ℝ)≤𝓝 2 from nhdsWithin_le_nhds))).exists
  have hz:=congrArg (fun t:Space=>t.1.2) he
  have hz':radial (model p) v=v.1.1 := by
    apply mul_right_cancel₀ hy.ne'
    simp [compact,hom,model,hw] at hz
    exact (sub_eq_zero.mp hz).symm
  have hf:=congrArg (fun t:Space=>t.1.1) he
  have ht:0<v.1.1 :=by
    rw [compact,hz'] at hf
    simp [hom,model,hw] at hf
    by_contra! hn
    linarith only [hf,mul_nonpos_of_nonpos_of_nonneg hn hy.le,
      mul_neg_of_neg_of_pos u.region.down (sq_pos_of_pos hy),
      mul_nonneg (sub_nonneg.mpr u.region.right.le) (sq_nonneg v.1.1)]
  obtain ⟨n,hn,hg⟩:=((eventually_gt_atTop (2:ℝ)).and (eventually_gt_atTop (u.limitRate 0 v/v.1.1))).exists
  exact ⟨n,hn,by rw [div_lt_iff₀ ht] at hg;unfold limitRate at *;rw [hz'];linarith only [hg]⟩

theorem finite_point (hf:(Limit.fixed (model p)).Finite) (hz:Trajectory (model p) z)
    (hs:∀ᶠ t in atTop,z (-t)∈u.inside) : ∃v∈Limit.omega (fun t=>z (-t)),0<v.2:=by
  by_contra! hn
  let w:=fun t=>z (-t)
  have hg:=Limit.reverse_solution hz.solution
  have he:∀v∈Limit.omega w,v.2=0:=fun v hv=>le_antisymm (hn v hv) (Limit.in_disk hg hv).2
  obtain ⟨a,ha,hz',ht⟩:=Limit.end_eq hg (Limit.equator_end hg (by rwa [Limit.fixed_reverse]) he)
  rw [smul_compact,neg_one_smul,neg_eq_zero] at hz'
  have hw:a.2=0:=he _ ht.mapClusterPt
  have hm:=mem_closure_of_tendsto ht hs
  obtain ⟨n,hn,hneg⟩:=u.drops hm hw ha hz'
  have hd:=u.boundary_rate (n:=n) ht hw (u.limit_cap hm hw).1 (hs.mono fun _ h=>⟨h.1,h.2.1⟩)
  obtain ⟨T,hT⟩:=eventually_atTop.mp (hs.and (hd.eventually (Iio_mem_nhds hneg)))
  have hr (s:ℝ) (hs:T≤s) : HasDerivAt (u.barrier n ∘ w) (-u.rate n (w s)) s:=by
    have h:=u.log_rate hz n (-s) (hT _ hs).1.1 (hT _ hs).1.2.1 (hT _ hs).1.2.2
    apply (h.comp s (hasDerivAt_id' s).fun_neg).congr_deriv
    rw [mul_neg_one]
  have hh:MonotoneOn (u.barrier n ∘ w) (Ici T):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun s h=>(hr s h).continuousAt.continuousWithinAt)
      (fun s h=>(hr s (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro s hs
    have h:=interior_subset hs
    rw [(hr s h).deriv]
    exact neg_nonneg.mpr ((u.rate_le (hT s h).1).trans (hT s h).2.le)
  have hstay:∀ᶠt in atTop,w t∈u.level n (u.barrier n (w T)):=
    (eventually_ge_atTop T).mono fun t ht=>⟨hg.mem _,(hT _ ht).1,hh (show T≤T from le_rfl) ht ht⟩
  exact (u.away hn (mem_closure_of_tendsto ht hstay)).1.ne' hw
end Chambers.Bautin.Sky.Lee