import RichTrack261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin Wheel Cut
variable {P:Base} {r:ℝ} {n:Plane}
theorem Box.home (h:Box P r) (hh:FreeWall P) (hz:vel P.W n=0) (hd:0<det P.W n) (hn:n≠0) :
    JoinedIn Pair.mixed (P.W,0,n) Branch.Mixed.stop := by
  obtain ⟨b,y,hb,hu,he⟩:=land hh ⟨r,h⟩
  let F:=advance P
  obtain ⟨z,hs,hz'⟩:=he.outer.find he.other (div_ne_zero (neg_ne_zero.mpr he.outer.slope) he.weight.ne')
  have ha (t:ℝ) (ht:t∈Icc 0 b) : ∃s,Outer (F t) s:=by
    rcases ht.2.lt_or_eq with hl|rfl
    · obtain ⟨w,hw⟩:=(hu _ ⟨ht.1,hl⟩).1
      exact ⟨w,hw.outer⟩
    exact ⟨_,he.outer⟩
  let N:=fun t=>second (F t) z
  have hx (t:ℝ) (ht:t∈Icc 0 b) :
      ContinuousAt N t ∧ vel (F t).W (N t)=0 ∧ N t≠0 := by
    obtain ⟨_,hh⟩:=ha t ht
    obtain ⟨hc,hz,hn⟩:=hh.other hs
    exact ⟨hc.comp (f:=F) (moves P).continuousAt,hz,fun e=>hn (congrArg Prod.snd e)⟩
  have hbase:Continuous (fun t=>(F t).W):=Base.contW.comp (moves P)
  let D:=fun t=>det (F t).W (N t)
  have hdet:ContinuousOn D (Icc 0 b):=by
    intro t ht
    exact (Zeros.det_continuous.continuousAt.comp (f:=fun t=>((F t).W,N t))
      (hbase.continuousAt.prodMk (hx _ ht).1)).continuousWithinAt
  have hgood (t:ℝ) (ht:t∈Icc 0 b) : 0<D t:=by
    by_contra! hy
    have hp:0<D b:=by unfold D N F;rw [hz'];exact he.mark
    obtain ⟨x,hx',he'⟩:=intermediate_value_Icc ht.2 (hdet.mono (Icc_subset_Icc_left ht.1)) ⟨hy,hp.le⟩
    have hw:x∈Icc 0 b:=⟨ht.1.trans hx'.1,hx'.2⟩
    obtain ⟨_,hy⟩:=ha x hw
    exact hy.simple _ (hx x hw).2.1 he'
  have h₀:N 0=n:=by
    obtain ⟨v⟩:=h.outer.view hz hd (h.last hz hd hn)
    obtain ⟨_,hk,hl⟩:=hx 0 ⟨le_rfl,hb.le⟩
    have hv:=hgood 0 ⟨le_rfl,hb.le⟩
    change 0<det (advance P 0).W (N 0) at hv
    change vel (advance P 0).W (N 0)=0 at hk
    rw [starts] at hk hv
    exact v.mark hk hv hl
  let L:=fun t:ℝ=>((F t).W,(0:Plane),N t)
  have hc:ContinuousOn L (Icc 0 b):= fun t ht=>
    (hbase.continuousAt.prodMk (continuousAt_const.prodMk (hx t ht).1)).continuousWithinAt
  have hpath (t:ℝ) (ht:t∈Icc 0 b) : L t∈Pair.mixed:=by
    rcases ht.2.eq_or_lt with rfl|hl
    · unfold L N F;rw [hz'];exact he.home.source_mem
    obtain ⟨⟨_,hw⟩,hk⟩:=hu _ ⟨ht.1,hl⟩
    exact hw.wall hk (hx t ht).2.1 (hgood t ht) (hx t ht).2.2
  have hg:MapsTo (fun t:ℝ=>b*t) unitInterval (Icc 0 b):=fun _ ht=>
    ⟨mul_nonneg hb.le ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 hb.le⟩
  have hf:JoinedIn Pair.mixed (L 0) (L b):=by
    apply JoinedIn.ofLine (hc.comp (continuous_const.mul continuous_id).continuousOn hg) (by simp) (by simp)
    rintro _ ⟨t,ht,rfl⟩;exact hpath _ (hg ht)
  change JoinedIn Pair.mixed ((advance P 0).W,0,N 0) ((advance P b).W,0,second (advance P b) z) at hf
  rw [h₀,starts,hz'] at hf
  exact hf.trans he.home
end Chambers.Sct.Rich