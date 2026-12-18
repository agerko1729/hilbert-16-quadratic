import CoveExtent261

/-! A common slice with no saddle loop. All chambers
    of the generic model with two cycles are joined. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
open Fade (tower axis is_tower Domain)
variable {f:Coeff} {b:Plane} {P:ℝ→Plane} {x y:ℝ}

variable {r X Y:ℝ}
theorem chart_up (h:Chart (r,X)) (hX:X≤Y) (hY:Y<1):Chart (r,Y):=by
  have hk (t:ℝ) (ht:t∈Icc X Y):Square (r,t):=⟨h.1.1,h.1.2.1.trans_le ht.1,ht.2.trans_lt hY⟩
  have hd (t:ℝ) (ht:t∈Icc X Y):HasDerivAt (fun z=>K (r,z)) (fderiv ℝ K (r,t) (0,1)) t:=
    (hk _ ht).smooth.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))
  have hh:StrictMonoOn (fun t=>K (r,t)) (Icc X Y):=by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(hd _ ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    exact (hk _ (interior_subset ht)).growth
  exact ⟨hk Y ⟨hX,le_rfl⟩,h.2.trans_le (hh.monotoneOn ⟨le_rfl,hX⟩ ⟨hX,le_rfl⟩ hX)⟩

theorem vertical (hb:Chart b) (hr:b.1≤1/100):Current b (fun t=>(b.1,b.2+t)):=
  ⟨hb,by simp,by apply ContDiffAt.analyticAt;fun_prop,.inl (small hb hr)⟩
theorem ascend (h:Chart (r,X)) (hr:r≤1/100) (hX:X≤Y) (hY:Y<1) (hf:Label f (map (r,X))):Label f (map (r,Y)):=by
  let S:Set ℝ:={t | t∈Icc X Y ∧ Label f (map (r,t))}
  have hs:S⊆Icc X Y:=fun _ h=>h.1
  have hk(t:ℝ)(ht:t∈Icc X Y):Chart (r,t):=chart_up h ht.1 (ht.2.trans_lt hY)
  have ht:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro t ht
    have hh:=closure_minimal hs isClosed_Icc ht
    have ha:ContinuousAt (fun z:ℝ=>map (r,z)) t:=
      (hk _ hh).1.plan_smooth.continuousAt.comp (f:=fun z:ℝ=>(r,z)) (x:=t) (continuousAt_const.prodMk continuousAt_id)
    exact ⟨hh,Label.limit (P:=fun z:ℝ=>map (r,z)) (y:=t) ha ((mem_closure_iff_frequently.mp ht).mono fun _ h=>h.2)⟩
  obtain ⟨w,hw,he⟩:=(isCompact_Icc.of_isClosed_subset ht hs).exists_isMaxOn ⟨X,⟨le_rfl,hX⟩,hf⟩ continuous_id.continuousOn
  rcases hw.1.2.eq_or_lt with rfl|hl
  · exact hw.2
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (Y-w) from Ioo_mem_nhdsGT (sub_pos.mpr hl)).and
    ((vertical (hk _ hw.1) hr).advance hw.2)).exists
  have hp:w+t∈S:=⟨⟨hw.1.1.trans (le_add_of_nonneg_right ht.1.le),by linarith only [ht.2]⟩,hh⟩
  exact ((lt_add_of_pos_right _ ht.1).not_ge (he hp)).elim

theorem joined {g:Coeff} {d:Plane} (hb:Chart b) (hd:Chart d) (hf:Label f (map b)) (hg:Label g (map d)):JoinedIn Chambers.U f g:=by
  let r:=min (1/100:ℝ) (min b.1 d.1)
  have h:0<r:=lt_min (by norm_num) (lt_min hb.1.1.1 hd.1.1.1)
  have hr:r≤1/100:=min_le_left ..
  obtain ⟨x,hx,hf⟩:=Fence.land h ((min_le_right ..).trans (min_le_left ..)) hb hf
  obtain ⟨y,hy,hg⟩:=Fence.land h ((min_le_right ..).trans (min_le_right ..)) hd hg
  rcases le_total x y with hh|hh
  · exact (vertical hy hr).unique (ascend hx hr hh hy.1.2.2 hf) hg
  exact (vertical hx hr).unique hf (ascend hy hr hh hx.1.2.2 hg)
theorem together:Shoal.Together:=by
  intro f g hf hg
  obtain ⟨b,hb,hf⟩:=shore hf
  obtain ⟨d,hd,hg⟩:=shore hg
  exact joined hb hd hf hg
theorem pairs_join:Shoal.PairsJoin:=together.pairs

end Chambers.Sct.Jump.Shoal.Cove
