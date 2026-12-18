import DuplexOriginalAnchor261

/-! Both approaches to the simultaneous-Hopf locus match those
of the negative-first branches. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Anchor
open Branch
variable (b : Bool)

theorem vpos : 0<v b := by cases b <;> norm_num [v]
theorem skew (d : ℝ) : 0<(model b d).μ ↔ b=true := by cases b <;> norm_num [model,P,h]
theorem rate (d : ℝ) : -(model b d).β=v b*1*d := by simp [model,P]

theorem path : Continuous (rail b) := by
  unfold rail Pair.ride
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro i;fin_cases i <;> simp [model,P,Pair.form] <;> fun_prop

theorem delta_neg : delta (rail b 0).1 <0 := by
  cases b <;> norm_num [delta,Binary.delta,rail,Pair.ride,Pair.form,model,P,v,h,c]

theorem cross_pos : 0<(model b 0).cross := by cases b <;> norm_num [model,P,v,h,c,Pair.cross]
theorem first_neg : L 2 (h b) 0 (c b)<0 := by cases b <;> norm_num [L,h,c]

theorem cusp : ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∃ z : Base,valid z ∧ (0<z.2.2 ↔ b=true) ∧ JoinedIn target (rail b d) (place 1 1 z (roof z)) := by
  have h₁ := (continuous_delta.comp (path b).fst).continuousAt.eventually_lt_const (delta_neg b)
  have h₂ := (show Continuous (fun d => (model b d).cross) by unfold model Pair.cross P;fun_prop).continuousAt.eventually_const_lt (cross_pos b)
  have h₃ := (show Continuous (fun d => L 2 (h b) d (c b)) by unfold L;fun_prop).continuousAt.eventually_lt_const (first_neg b)
  filter_upwards [(h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with d hd hp
  change 0<d at hp
  have heq : (rail b d).1=(model b d).form (-(model b d).β) := by rw [rate];rfl
  have ht := hd.1
  change delta (rail b d).1<0 at ht
  rw [heq] at ht
  have hA : (model b d).RailData :=
    ⟨good (vpos b) zero_lt_one (by norm_num),by cases b <;> norm_num [model,P,h],hd.2.1,
      ((model b d).delta_eq (-(model b d).β) 0).trans_ne ht.ne⟩
  have hB : (model b d).β<0 := by rw [←neg_pos,rate];exact mul_pos (mul_pos (vpos b) zero_lt_one) hp
  have hi : angularTag ((model b d).form (-(model b d).β))=1 := by
    change (if 0<delta _ then 3 else 1)=1
    rw [ite_eq_right ht.not_gt]
  have hf : Hopf.first ((model b d).form (-(model b d).β)) (1,0)<0 := by
    rw [rate]
    change Hopf.first (F (v b) 1 2 (h b) d (c b)) (1,0)<0
    rw [Branch.first (vpos b) zero_lt_one (by norm_num)]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (mul_pos (vpos b) zero_lt_one)) hd.2.2
  obtain ⟨z,hz,hx,hj⟩ := start_wall hA hB hi hf
  rw [rate] at hj
  exact ⟨z,hz,hx.trans (skew b d),hj⟩

theorem meets :
    ∃ z : Base,valid z ∧ (0<z.2.2 ↔ b=true) ∧ JoinedIn target (pivot b) (place 1 1 z (roof z)) := by
  obtain ⟨d,hd,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (cusp b)
  obtain ⟨a,ha,hb⟩ := exists_between (show 0<d from hd)
  obtain ⟨z,hz,he,hj⟩ := h ⟨ha,hb⟩
  have hr : JoinedIn target (rail b 0) (rail b a) := by
    use ⟨⟨fun t => rail b (a*t.val),(path b).comp (continuous_const.mul continuous_subtype_val)⟩,
      by simp,by simp⟩
    intro t
    rcases t.2.1.eq_or_lt with ht|ht
    · change rail b (a*t.val)∈target;rw [←ht,mul_zero];exact (connection b).source_mem
    obtain ⟨_,_,_,hp⟩ := h ⟨mul_pos ha ht,(mul_le_of_le_one_right ha.le t.2.2).trans_lt hb⟩
    exact hp.source_mem
  exact ⟨z,hz,he,(connection b).symm.trans (hr.trans hj)⟩
end Chambers.Twin.Anchor