import SkiesBirchFloor261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

variable {a:Price} {P:Params→Prop}
theorem floor (h:Stop P a v p x):∃u y,Floor P a v u y:=by
  let S:=strip P a v p.A
  have hp:(code p,x)∈closure S:=subset_closure ⟨le_rfl,h⟩
  have hc:IsCompact (closure S):=compact_strip h.act.1 p.A
  obtain ⟨z,hz,hm⟩:=hc.exists_isMinOn ⟨_,hp⟩ (show Continuous (fun z:Zone=>z.1.2.1) by fun_prop).continuousOn
  let u:=form z.1
  let y:=z.2
  have least (r) (w) (ha:Stop P a v r w):u.A≤r.A:=by
    rcases le_total r.A p.A with hi|hi
    · exact hm (subset_closure (show (code r,w)∈S from ⟨hi,ha⟩))
    exact (hm hp).trans hi
  obtain ⟨b,hb,hj⟩:=mem_closure_iff_seq_limit.mp hz
  let t:=fun n=>form (b n).1
  let c:=fun n=>(b n).2
  have hw(n):Stop P a v (t n) (c n):=(hb n).2
  have hl(n):Cool (t n):=(hw n).glow.cool
  have hv:Tendsto (fun n=>code (t n)) atTop (𝓝 (code u)):=hj.fst_nhds
  have ht:Tendsto c atTop (𝓝 y):=hj.snd_nhds
  have hg:v.fit u:=⟨tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hw n).act.1.1)) hv.fst_nhds.fst_nhds,
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hw n).act.1.2)) hv.fst_nhds.snd_nhds⟩
  have hy:a.foot≤y:=ge_of_tendsto ht (Eventually.of_forall fun n=>(hw n).cost.above)
  have hY:=a.pos.trans_le hy
  have ha:1≤u.A:=ge_of_tendsto hv.snd_nhds.fst_nhds (Eventually.of_forall fun n=>(hl n).tall.le)
  have hq:u.q=p.q:=hg.1.symm.trans h.act.1.1
  have hC:u.C=p.C:=hg.2.symm.trans h.act.1.2
  have hs:Sun u:=⟨zero_lt_one.trans_le ha,hq.symm ▸ h.glow.left,hq.symm ▸ h.glow.right,hC.symm ▸ h.glow.down,
    by rw [Params.k,hq,hC];exact h.glow.gap⟩
  have hθ:0<u.θ:=by simp only [Params.θ,Params.k,hq,hC];exact h.glow.angle
  have hi:Index u:=⟨by linarith only [hs.left],hq.symm ▸ h.glow.cool.low,hs.left.ne',hs.down.ne,hθ⟩
  have hk:=params_cont (v:=code u) hi hs.pos
  have he:u.α=0:=tendsto_nhds_unique (hk.1.tendsto.comp hv)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hl n).pole.symm))
  have hu:u.θ≤u.β:=by
    apply ge_of_tendsto (hk.2.1.tendsto.comp hv)
    refine Eventually.of_forall fun n=>?_
    rw [show u.θ=(t n).θ by simp only [Params.θ,Params.k,←hg.1,←hg.2,←(hw n).act.1.1,←(hw n).act.1.2]]
    exact (hw n).glow.surplus.le
  have hr:=rest hs ha he (hθ.trans_le hu)
  have hwide:Tendsto (fun n=>X (t n)^6) atTop (𝓝 (X u^6)):=((width_reg (code u)).continuousAt.tendsto.comp hv).pow 6
  have hh:moss u y≤a.rain*X u^6:=le_of_tendsto_of_tendsto
     ((moss_reg hs hY).continuousAt.tendsto.comp (hv.prodMk_nhds ht)) (tendsto_const_nhds.mul hwide)
     (Eventually.of_forall fun n=>(div_le_iff₀ (pow_pos (hl n).broad 6)).mp (hw n).cost.rain)
  have hM:moss u y≤0:=hh.trans (mul_nonpos_of_nonpos_of_nonneg a.wet.le (by positivity))
  have hR:y<1:=by
    apply (le_of_tendsto ht (Eventually.of_forall fun n=>(hw n).cost.low.le)).lt_of_ne
    intro hh
    rw [hh,moss,sub_self,zero_mul,sub_zero,Shelf.red,u.interpolate_e hr.pos hr.bank.ne',hr.pole] at hM
    linarith only [hr.away,hM]
  have hW:well u y≤0:=by
    rw [moss_eq hr hY];exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (add_pos hs.pos hY) (sq_pos_of_pos hY)).le hM
  have hB:=shadow_pos hr hθ hu ⟨hY,hR⟩ hW
  have hE:Cool u:=⟨hr,hθ,hB,hq.symm ▸ h.glow.cool.low⟩
  have hG:Tendsto (fun n=>grade (t n)) atTop (𝓝 (grade u)):=(Vale.grade_cont hi).tendsto.comp hv
  have hS:Cost a u y:=by
    refine ⟨hy,hR,(div_le_iff₀ (pow_pos hB 6)).mpr hh,fun hh=>?_⟩
    apply (div_le_iff₀ (pow_pos hB 6)).mpr
    apply le_of_tendsto_of_tendsto hG (tendsto_const_nhds.mul hwide)
    refine Eventually.of_forall fun n=>(div_le_iff₀ (pow_pos (hl n).broad 6)).mp ((hw n).cost.snow (hh.trans ?_))
    unfold Focused.strength
    rw [←(hw n).act.1.1,hg.1]
    exact mul_le_mul_of_nonneg_left (by linarith only [least _ _ (hw n)]) hs.bank.le
  have hd:0≤v.L u:=ge_of_tendsto (v.L_cont.continuousAt.tendsto.comp hv)
    (Eventually.of_forall fun n=>(hw n).act.2.2.1.le)
  exact ⟨u,y,hS,hE,⟨hg,hE.quay (hS.opens hE),hd.lt_of_ne (intact v u hg hE).symm,h.act.2.2.2⟩,
    le_of_tendsto hG (Eventually.of_forall fun n=>(hw n).glow.neg.le),least,closure_mono (fun _ h=>h.2) hz⟩
end Chambers.Skies.Median.Haven.Birch