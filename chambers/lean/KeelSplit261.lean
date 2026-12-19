import KeelUnique261

/-! The inner contact either meets the
    limiting simple repeller, or strictly
    lowering its displacement works on
    the full one-orbit side. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open Ascend.Motion (col)
variable {d:Site}
theorem Inside (h:Inner a v x) (k:Peak v a) (ha:0<(decode v).α) (hf:Blocked f)
    (hn:¬ Follows a v x):InitialSign f a v x:=by
  have hm:∀ᶠ w:Node in 𝓝 (x,v),¬Solo a w.2 w.1:=not_frequently.mp hn
  obtain ⟨S,hS,T,hT,hu⟩:=mem_nhds_prod_iff.mp hm
  obtain ⟨l,r,hr,hs⟩:=mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨q,hq,_,hw⟩:=(show LimitRay a v x from .inr h.1.1).above k
  have ht:=lt_min hr.2 hq
  obtain ⟨y,hy,hneg⟩:=((show ∀ᶠ t in 𝓝[<] x,t∈Ioo (max l 0) x from Ioo_mem_nhdsLT
    (max_lt hr.1 h.1.1.ray.pos)).and (Strong.left k ha h)).exists
  have hb:Jump.window a v y q:=fun t hh=>hw _ ⟨((le_max_right ..).trans_lt hy.1).trans_le hh.1,hh.2⟩
  have hne:∀ᶠ w in 𝓝 v,D a (y,w)<0:=(Shoal.ca k (hb _ ⟨le_rfl,(hy.2.trans hq).le⟩)).eventually_lt_const hneg
  filter_upwards [continuousAt_fst.eventually_mem (Ioo_mem_nhds hy.2 ht),continuousAt_snd.eventually hT,
    continuousAt_snd.eventually (k.window hb),continuousAt_snd.eventually hne,continuousAt_snd.eventually k.place] with z hz hT hw ht hg hl _
  by_contra! hp
  obtain ⟨s,h⟩:=(hg hl.1.place hl.2.target_mem).linked hl.2 hf.one
  have hc:Jump.window a z.2 y z.1:=fun _ he=>hw _ ⟨he.1,he.2.trans ((hz.2.trans_le (min_le_right ..)).le)⟩
  obtain ⟨u,hu',he,_⟩:=One.Stable.find_cross true (f:=scalar a z.2) hz.1
    (fun _ hi=>((hc _ hi).regular h.frame.zero).1.sub analyticAt_id) ⟨ht.le,hp⟩
  have hi:=h.only _ ⟨h.frame.zero,h.frame.height,hc _ hu',sub_eq_zero.mp he⟩
  rw [hi] at hu'
  have hh:s∈S:=hs ⟨((le_max_left ..).trans_lt hy.1).trans_le hu'.1,hu'.2.trans_lt (hz.2.trans_le (min_le_left ..))⟩
  exact hu (show (s,z.2)∈S×ˢT from ⟨hh,hT⟩) h

theorem shield_inner (k:Peak v a) (hf:Blocked f) (hq:Fixed v) (ha:0<(decode v).α)
    (h:Inner a v x) (hn:¬Follows a v x) (hd:col (D a) (0,d) (x,v)<0):Shield f a v d:=by
  apply guarded k
  rintro y (⟨_,hh,_⟩|hh)
  · exact (ha.ne' hh).elim
  have he:=Strong.unit_unique k ha hq h.1 hh
  subst y
  have hs:=k.at_hit h.1.1
  have hm:=hs.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (linear v d)) (by rw [(line_move v d).home])
  filter_upwards [descend hs (hm.deriv.trans_lt hd),continuousAt_fst.eventually (Inside h k ha hf hn)] with z hz hg ht
  exact ((hz ht.2.1).trans (hg ht.1 ht.2.2.1.ray.pos)).ne (sub_eq_zero.mpr ht.2.2.1.fix)

theorem Follows.clear (h:Follows a v x) (k:Peak v a) (ha:2≤(decode v).A) (hi:Hit a v x):¬circuit (F v):=by
  intro hn
  obtain ⟨c,p,hp⟩:=panel k ha hn
  exact excludes k p hp (.inr hi) h
theorem Follows.right (h:Follows a v x) (k:Peak v a) (ha:0<(decode v).α) (hi:Hit a v x):∀ᶠ t in 𝓝[>] x,0<D a (t,v):=by
  obtain ⟨q,hq,_,hw⟩:=(show LimitRay a v x from .inr hi).above k
  filter_upwards [Ioo_mem_nhdsGT hq,(Strong.isolated k ha hi).filter_mono (nhdsGT_le_nhdsNE _)] with t ht he
  exact h.pos (.inr hi) k ht.1 (fun _ h=>hw _ ⟨h.1,h.2.trans ht.2.le⟩) he

end Chambers.Sct.Jump.Shoal.Keel