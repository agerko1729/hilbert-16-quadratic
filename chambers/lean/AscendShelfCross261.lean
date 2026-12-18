import AscendShelfContinue261
import AscendShelfPrepare261

/-! An ordinary weak pair with the exact limiting
angular data lies on each sufficiently short guarded
translation from the limit of the incoming pairs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
variable {x : U} {v : Site} {i b ε : ℝ} {S : Set Site}

theorem Prepared.cross (hs : Prepared S v i b) (h : Approach x v) (hG : ∀ w∈S,GoodPair x w)
    (hb : ∀ᶠ w in 𝓝 v,Barrier x i b w) (he : 0<ε) :
    ∃ t∈Ioo 0 ε,GoodPair x (glide i b v t) := by
  obtain ⟨r,K,hK,hS,hP⟩ := hs
  let G := fun z : (Site × ℝ) × ℝ => glide i b z.1.1 z.2
  have ha : AnalyticAt ℝ G ((v,r),0) := analyticAt_fst.comp (slide_reg (r:=r) h i b)
  have h₀ : G ((v,r),0)=v := same _ _ _
  have hs : ∀ᶠ z in 𝓝 ((v,r),(0:ℝ)), z.2<ε ∧ ContinuousAt G z ∧
      (z.1∈insert (v,r) K → 0<z.2 → Stage x i b (G z)) := by
    have ht := ha.continuousAt.tendsto
    rw [h₀] at ht
    filter_upwards [continuousAt_snd.eventually_mem (Iio_mem_nhds he),ha.eventually_analyticAt,
      ht.eventually (valid h.range h.focused.amplitude),ht.eventually hb,hP] with z hz ha hr hb hp
    exact ⟨hz,ha.continuousAt,fun hv he => ⟨hr.1,hp hv he,hb⟩⟩
  obtain ⟨T,hT,hstage⟩ := Motion.duration hs
  have hpoint := hstage.self_of_nhds
  have he : T<ε := (hpoint T ⟨hT.le,le_rfl⟩).1
  have hh : ∀ᶠ w in 𝓝 (v,r), w∈K → ∀ t∈Icc 0 T, GoodPair x (G (w,t)) := by
    filter_upwards [hstage] with w hw hK
    apply retain (hG _ (hS w hK)) hT
    · intro t ht
      have hd : ContinuousAt (fun u => (w,u)) t := continuousAt_const.prodMk continuousAt_id
      exact ((hw t ht).2.1.comp hd)
    exact fun t ht => (hw t ⟨ht.1.le,ht.2⟩).2.2 (mem_insert_of_mem _ hK) ht.1
  have ht : ∀ t∈Ioc 0 T,Touch x (glide i b v t) ∧ Stage x i b (glide i b v t) := by
    obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp hK
    intro t ht
    have hi : t∈Icc 0 T := ⟨ht.1.le,ht.2⟩
    have ha := hpoint _ hi
    refine ⟨?_,ha.2.2 (mem_insert _ _) ht.1⟩
    apply isClosed_closure.mem_of_tendsto (ha.2.1.tendsto.comp (hl.prodMk_nhds tendsto_const_nhds))
    exact (hl.eventually hh).mono (fun n hn => (hn (hz n) t hi).1)
  obtain ⟨t,ht,hg⟩ := cross_stage (grounded h.focused) hT ht
  exact ⟨t,⟨ht.1,ht.2.trans_lt he⟩,hg⟩

end Chambers.Ascend.Shelf