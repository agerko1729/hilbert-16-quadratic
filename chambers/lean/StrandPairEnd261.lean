import StrandEdgeAlong261

/-! Exact double count in the three-direction
    one-saddle row with the given signs. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
open Edge
variable {q Q C D A H:ℝ} {g:Coeff}
theorem Label.joins (h:Label f (tower ((q,C),A))) (k:Label g (tower ((Q,D),H)))
    (hd:Domain ((q,C),A)) (he:Domain ((Q,D),H)):JoinedIn U f g:=by
  have hq:q∈Ioo 0 (1/3):=⟨hd.1,hd.2.1⟩
  have hQ:Q∈Ioo 0 (1/3):=⟨he.1,he.2.1⟩
  have hm:0<min C D:=lt_min hd.2.2.1 he.2.2.1
  obtain ⟨δ,ht,hh,hs⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (lim q-A) from Ioo_mem_nhdsGT (sub_pos.mpr hd.2.2.2.2)).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (lim Q-H) from Ioo_mem_nhdsGT (sub_pos.mpr he.2.2.2.2)).and
    (stripe hq hQ hm))).exists
  obtain ⟨c,hc,hf⟩:=h.reaches hd (lt_sub_comm.mp ht.2).le (sub_lt_self _ ht.1)
  obtain ⟨d,hd',hg⟩:=k.reaches he (lt_sub_comm.mp hh.2).le (sub_lt_self _ ht.1)
  let P(t:ℝ):Space:=((link q Q t,link c d t),lim (link q Q t)-δ)
  have hP (t:ℝ) (ht:t∈Icc 0 1):ContinuousAt P t ∧ Clean (tower (P t)):=by
    have hz:= (span ht hq hQ).1
    refine ⟨?_,hs t ht _ (bot ht ((min_le_left ..).trans hc) ((min_le_right ..).trans hd'))⟩
    unfold P lim link
    unfold link at hz
    fun_prop (disch:=positivity)
  have hf':Label f (tower (P 0)):=by simpa only [P,link0] using hf
  have hg':Label g (tower (P 1)):=by simpa only [P,link1] using hg
  exact Label.unique (hP _ ⟨zero_le_one,le_rfl⟩).2 (Label.along hP hf') hg'
theorem together:Together:=by
  intro f g hf hg
  obtain ⟨u,hu,hf⟩:=entrance hf
  obtain ⟨v,hv,hg⟩:=entrance hg
  rw [←is_tower hu.1] at hf
  rw [←is_tower hv.1] at hg
  exact hf.joins hg hu.domain hv.domain
end Chambers.Sct.Jump.Fade

namespace Chambers.Sct
theorem pairs_join : PairsJoin:= Jump.Fade.together.pairs
theorem doubles_compare {x y : Row} (hx:x∈doubles) (hy:y∈doubles) (he:bit x=bit y) :
    ConnectedComponents.mk x=ConnectedComponents.mk y:=pairs_join.traces hx hy he
theorem doubles_count : (ConnectedComponents.mk '' doubles).encard=2:=pairs_join.count
end Chambers.Sct