import SkiesGustFarther261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}
variable (h:w.Roots)
include h
theorem not_weak (ht : tr w.f w.q^2≤4*det w.f w.q) (hv : tr w.f w.q≠0) (p : Space) : ¬Limit.weak w.f p := by
  rintro ⟨hp,hw,hd,hh⟩
  obtain ⟨_,hl,hr⟩ := exclusive_closed h ht
  rcases h.marks (finite_zero hw.ne' hp.2).2 hd.le with he|he|he <;> rw [he] at hh
  · exact hl.ne hh
  · exact hv hh
  exact hr.ne' hh


theorem seen_open_ball (ht : t∈found d w) : t^2<4*(w.C^2*det w.f w.q) := by
  have hu := Lit.turns (at_roots h t) (s:=d) (.inr ⟨ht.1.signed (at_roots h t),ht.2⟩)
  unfold Turns at hu
  rw [at_det h] at hu
  calc
    _ = w.C^2*tr (atRate w t).f w.q^2 := by rw [←mul_pow,at_rate h]
    _ < w.C^2*(4*det w.f w.q) := mul_lt_mul_of_pos_left hu (sq_pos_of_pos h.hC)
    _ = _ := by ring
theorem closed_seen (ht : t∈closure (found d w)) : tr (atRate w t).f w.q^2≤4*det (atRate w t).f w.q := by
  have he : t^2≤4*(w.C^2*det w.f w.q) :=
    closure_minimal (show found d w⊆{t|t^2≤4*(w.C^2*det w.f w.q)} from fun _ hv=>(seen_open_ball h hv).le)
      (isClosed_le (continuous_id.pow 2) continuous_const) ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.hC)
  rw [←mul_pow,at_rate h,show det (atRate w t).f w.q=det w.f w.q from at_det h t,
    mul_left_comm]
  exact he

theorem compact_found:IsCompact (closure (found d w)):=by
  let R:=4*(w.C^2*det w.f w.q)+1
  have hf:found d w⊆Icc (-R) R:=by
    intro t ht
    have hv:=seen_open_ball h ht
    unfold R
    constructor <;>nlinarith only [hv,sq_nonneg (t+1),sq_nonneg (t-1)]
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hf isClosed_Icc)
theorem arises (hu:test w<0) (ht:t∈closure (found d w)) (hp:Off d (atRate w t)) (hn:¬Possible d w):
    Wake (atRate w t):=by
  by_contra he
  have hr:=at_roots h t
  have hv:=closed_seen h ht
  have hc:Continuous (fun q:ℝ×Space=>((atRate w q.1).f,q.2)):=
    ((continuous_rate h).comp continuous_fst).prodMk continuous_snd
  have hw:(force w d).Valid (atRate w t).f:=weighted hr hv hu hp.2
  have hk:∀ᶠ u in 𝓝 t,∀p∈disk,¬(force w d).Point (atRate w u).f p:=by
    apply Chambers.disk_compact.eventually_forall_of_forall_eventually
    intro p _
    by_contra! hz
    obtain ⟨z,T,hz,_⟩:=(force w d).pointed_limit hr.regular_roots hr.chart.infty.1 hw
      (not_weak hr hv (right_ne_zero_of_mul (hp.signed hr).ne') p) ((hc.tendsto (t,p)).frequently hz)
    exact he ⟨_,hz.projects,wraps_closed hr hv _ hz.projects,hr.zn.2.1⟩
  apply mem_closure_iff_frequently.mp ht
  filter_upwards [hk] with u hh hw
  obtain ⟨p,hp,hz⟩:=quiet (at_roots h u) (mt (poss ..).mp hn) hu hw.1 hw.2
  exact hh _ hp hz
theorem acquires (hu:test w<0) (ht:t∈found d w):Possible d w:=by
  by_contra hn
  have hc:Continuous (fun u:ℝ=>d*u):=by fun_prop
  obtain ⟨E,hE,hh⟩:=(compact_found (d:=d) h).exists_isMaxOn ⟨t,subset_closure ht⟩ hc.continuousOn
  have hp:=off_forward ht.1 (hh (subset_closure ht))
  have ha:=arises h hu hE hp hn
  obtain ⟨v,hv,hm⟩:=farther (at_roots h E) (mt (poss ..).mp hn) hu hp ha
  rw [reset_found] at hv
  rw [rt] at hm
  exact hm.not_ge (hh (subset_closure hv))
theorem qualifies (hu:test w<0) (ht:Off d w) (ha:Wake w):Possible d w:=by
  apply acquires (t:=rate w) h hu
  change Off d (atRate w (rate w)) ∧ Wake (atRate w (rate w))
  rw [rt_self];exact ⟨ht,ha⟩
theorem small (hu:test w<0) (ht:Weak w) (he:d*ell w<0) (hm:0≤d*w.m):Possible d w:=by
  have hn:=right_ne_zero_of_mul he.ne
  obtain ⟨t,ht',ha⟩:=((detunes _ hn).and_eventually (near_detune h ht hn zero_lt_one)).exists
  obtain ⟨G,hG,_⟩:=ha ht'
  have hr:rate w=0:=by rw [rate,←h.tq,ht,mul_zero]
  have hv:0<d*t:=by
    apply pos_of_mul_pos_left _ (sq_nonneg (ell w))
    nlinarith only [mul_pos_of_neg_of_neg he ht']
  apply acquires (t:=t) h hu
  refine ⟨⟨by rwa [rt],?_⟩,G,hG.1.1,hG.2.2,(at_roots h t).zn.2.1⟩
  rw [at_m,hr,sub_zero,mul_add];exact add_pos_of_nonneg_of_pos hm hv
end Chambers.Skies.Median.Coast.Gust