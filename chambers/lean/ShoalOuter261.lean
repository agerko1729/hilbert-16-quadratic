import ShoalPair261

/-! The larger of two returns has strictly negative slope. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open One.Stable
structure Outer (a : Site→Plane) (v : Site) (x : ℝ) : Prop where
  frame : Frame v a
  reg : F v∈U
  hit : Hit a v x
  last : ∀ y,Hit a v y → y≤x
  down : dr a (x,v)<0
theorem Frame.card (h : Frame v a) (hc : (field (F v)).cycles.encard=2) :
    (Ascend.hits (decode v).field (a v)).encard=2:=by
  have he : (field (F v)).cycles=(decode v).field.nest (a v):=by
    ext G;exact ⟨fun hp=>⟨hp,h.zero,h.toPeak.surrounds _ hp.1⟩,fun hp=>hp.1⟩
  rw [he] at hc
  have hm : a v∈(decode v).field.marks:=by
    change ((decode v).field.nest (a v)).Nonempty
    by_contra! he
    rw [he,encard_empty] at hc;norm_num at hc
  have hg:=(disk_marks (decode v).field).subset_good hm
  exact (le_antisymm (Ascend.hit_count hg (horiz _) h.tr_neg.ne) (Ascend.nest_hits ..)).trans hc
theorem Frame.outer_of (h : Frame v a) (hu : F v∈U) (hx : Hit a v x) (hy : Hit a v y)
    (hxy : x<y) (hh : ∀ s,Hit a v s → s=x ∨ s=y):Outer a v y:=by
  refine ⟨h,hu,hy,fun _ hs=>(hh _ hs).elim (fun he=>he.trans_le hxy.le) Eq.le,?_⟩
  have hn (s : ℝ) (hs : Hit a v s) : deriv (scalar a v) s≠0:=fun he=>
    nonneutral hu (h.tangent ⟨hs,(dr_eq (h.at_hit hs).differentiableAt).trans he⟩)
  obtain ⟨L,R,hL,hla,hb,hl,_,ht⟩:=Ascend.sink_window hy h.tr_neg hx.ray.pos hxy.le
  have hr : window a v L y:=fun _ hz=>ht _ ⟨hL.trans_le hz.1,hz.2.trans hb.le⟩
  have h₁ : scalar a v x=0:=sub_eq_zero.mpr hx.fix
  have h₂ : scalar a v y=0:=sub_eq_zero.mpr hy.fix
  obtain ⟨u,huc,he,hp⟩:=find_cross true (f:=scalar a v) hla
    (fun _ hz=>((hr _ ⟨hz.1,hz.2.trans hxy.le⟩).regular h.zero).1.sub analyticAt_id) ⟨hl.le,h₁.ge⟩
  have ha : Hit a v u:=⟨h.zero,h.height,hr _ ⟨huc.1,huc.2.trans hxy.le⟩,sub_eq_zero.mp he⟩
  have he:=(hh _ ha).resolve_right (huc.2.trans_lt hxy).ne
  subst u
  have hp : 0<deriv (scalar a v) x:=lt_of_le_of_ne hp (hn _ hx).symm
  obtain ⟨u,huc,he,hd⟩:=find_cross false (f:=scalar a v) hxy
    (fun _ hz=>((hr _ ⟨hla.le.trans hz.1,hz.2⟩).regular h.zero).1.sub analyticAt_id) ⟨h₁.ge,h₂.le⟩
  have ha : Hit a v u:=⟨h.zero,h.height,hr _ ⟨hla.le.trans huc.1,huc.2⟩,sub_eq_zero.mp he⟩
  change deriv (scalar a v) u≤0 at hd
  have he:=(hh _ ha).resolve_left (fun e=>hp.not_ge (e ▸ hd))
  subst u
  rw [dr_eq (h.at_hit hy).differentiableAt]
  exact hd.lt_of_ne (hn _ hy)
theorem Frame.outer (h : Frame v a) (hu : F v∈U) (hc : (field (F v)).cycles.encard=2) :
    ∃ x,Outer a v x:=by
  obtain ⟨x,y,hne,he⟩:=Set.encard_eq_two.mp (h.card hc)
  have hp (s:ℝ) (hs:s∈({x,y} : Set ℝ)) : Hit a v s:=by
    rw [←he] at hs;exact ⟨h.zero,h.height,hs.1,sub_eq_zero.mp hs.2⟩
  have hh (s:ℝ) (hs:Hit a v s) : s=x ∨ s=y:=by
    change s∈({x,y}:Set ℝ);rw [←he];exact ⟨hs.ray,sub_eq_zero.mpr hs.fix⟩
  have hx:=hp x (by simp)
  have hy:=hp y (by simp)
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · exact ⟨_,h.outer_of hu hx hy hxy hh⟩
  exact ⟨_,h.outer_of hu hy hx hxy fun _ hz=>(hh _ hz).symm⟩

theorem Outer.far (h : Outer a v x) (hy : x<y) (hr : window a v x y) : D a (y,v)<0:=by
  by_contra! hn
  have hh : scalar a v x=0:=sub_eq_zero.mpr h.hit.fix
  obtain ⟨u,hu,he,hb⟩:=find_cross true (f:=scalar a v) hy
    (fun _ ht=>((hr _ ht).regular h.frame.zero).1.sub analyticAt_id) ⟨hh.le,hn⟩
  have he:=(h.last u ⟨h.frame.zero,h.frame.height,hr _ hu,sub_eq_zero.mp he⟩).antisymm hu.1
  subst u
  change 0≤deriv (Confinement.delta (decode v).field (a v)) x at hb
  rw [←dr_eq (h.frame.at_hit h.hit).differentiableAt] at hb
  exact h.down.not_ge hb

end Chambers.Sct.Jump.Shoal
