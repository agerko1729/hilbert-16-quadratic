import AscendEachWarm261

/-! The pair of single nests is transported along actual
    paths in the regular coefficient space. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Pure)
open Chambers.Affine
variable {p q : Params} {m n : Plane} {f g : Coeff}

def Single (f : Coeff) := ∃m,vel f m=0 ∧ sizes f m=(2,1)

theorem single_constant : IsLocallyConstant (fun f : U=>Single f.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨f,hf⟩
  have hl := regular_of_mem hf
  have hs := simple_of_mem hf
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have ht : ∀ᶠg in 𝓝 f,∀m∈zeros f,vel g (b m g)=0 → sizes g (b m g)=sizes f m := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro m hm
    have ht := (hb m hm).continuous.tendsto
    rw [(hb m hm).start] at ht
    exact (tendsto_id.prodMk_nhds ht).eventually ((Capture.upper f hf).mark hf hm)
  have hc := (continuous_subtype_val.tendsto (⟨f,hf⟩:U))
  filter_upwards [hc.eventually hbij,hc.eventually ht] with g hg ht
  apply propext
  constructor
  · rintro ⟨a,ha,h₁⟩
    obtain ⟨m,hm,rfl⟩ := hg.2.2 ha
    exact ⟨m,hm,(ht m hm ha).symm.trans h₁⟩
  rintro ⟨m,hm,h₁⟩
  exact ⟨_,hg.1 hm,(ht m hm (hg.1 hm)).trans h₁⟩

theorem Single.within (h : Single f) (hj : JoinedIn U f g) : Single g := by
  have hv := mk_eq_of_joined hj.joined_subtype
  exact (single_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp hv) mem_connectedComponent).mp h

theorem pure_iff (hf : f∈U) : Pure f ↔ (Zeros.saddles f).ncard=0 := by
  have hfin : (Zeros.saddles f).Finite := (Zeros.finite (regular_of_mem hf) (simple_of_mem hf)).subset (fun _ h=>h.1)
  rw [ncard_eq_zero hfin,eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx=>(h x hx.1).not_gt hx.2,fun h x hx=>
    (lt_or_gt_of_ne (simple_of_mem hf x hx)).resolve_left (fun he=>h x ⟨hx,he⟩)⟩

theorem same_pure (h : Pure f) (hj : JoinedIn U f g) : Pure g := by
  have he := congrArg (fun v=>v.2.1) (profile_eq (mk_eq_of_joined hj.joined_subtype))
  exact (pure_iff hj.target_mem).mpr (he.symm.trans ((pure_iff hj.source_mem).mp h))

theorem Single.up (h : Single (model p)) (hp : LargerSide p) (hu : model p∈U) :
    ∃m,Data (2,1) p m := by
  obtain ⟨m,hz,hs⟩ := h
  have he := (axis_zero hp ((evalu _ _).trans hz)).1
  rcases lt_or_gt_of_ne he with hy|hy
  swap;exact ⟨m,data hp hy hu hs (by norm_num) (by norm_num)⟩
  obtain ⟨a,ho,hne⟩ := second hs (by norm_num)
  have hm : occupied (model p) m := occupied_iff.mpr (by rw [hs];norm_num)
  have hn : sizes (model p) a=(2,1) := by
    have he := counts hm ho hne
    rw [hs] at he
    have ht : (1:ℕ∞)+1=1+(sizes (model p) a).2 := (by norm_num : (1:ℕ∞)+1=2) |>.trans he
    have ha : (1:ℕ∞)≠⊤ := by simp
    have hv : (sizes (model p) m).1=2 := congrArg Prod.fst hs
    exact Prod.ext hv (le_antisymm
      ((ENat.add_le_add_iff_left ha).mp ht.ge) ((ENat.add_le_add_iff_left ha).mp ht.le))
  have ht := opposite hm ho hne
  simp [jac,model] at ht
  have ha : 0<a.2 := pos_of_mul_neg_right ht hy.le
  exact ⟨a,data hp ha hu hn (by norm_num) (by norm_num)⟩

structure Strong (p : Params) : Prop extends LargerSide p where
  pure : Pure (model p)
  live : model p∈U
  one : Single (model p)

theorem Strong.data (h : Strong p) : ∃m,Data (2,1) p m := h.one.up h.toLargerSide h.live

theorem Strong.join (h : Strong p) (hq : LargerSide q) (hj : JoinedIn U (model p) (model q)) : Strong q :=
  ⟨hq,same_pure h.pure hj,hj.target_mem,h.one.within hj⟩

theorem Strong.flip (h : Strong p) : Strong p.flipped := by
  obtain ⟨m,hm⟩ := swap h.data.choose_spec
  exact ⟨hm.toLargerSide,h.toLargerSide.pure_back h.pure,hm.live,_,(evalu _ _).symm.trans hm.zero,hm.size⟩

theorem Strong.hot (h : Strong p) : p.α<0 := by
  obtain ⟨m,hm⟩ := h.data
  rcases FourCycles.Params.sign_of_upper_mark h.toLargerSide.hp hm.high hm.mark with ht|ht|ht
  · exact ((warm hm).not_gt ht.1).elim
  · exact ((warm hm).ne' ht.1).elim
  exact ht.2

theorem Strong.descends (h : Strong p) : ∃m,Well p m ∧ Falling p m := by
  obtain ⟨m,hm⟩ := h.data
  obtain ⟨G,hG⟩ := hm.mark
  obtain ⟨x,hx⟩ := crossed hG.2.1 hm.high hG.1.1 hG.2.2
  exact ⟨_,pure_well h.toLargerSide h.pure hm.zero hm.high,source_falling hx (warm hm)⟩

theorem Strong.band (h : Strong p) : Band p := by
  obtain ⟨m,hm,hg⟩ := h.descends
  obtain ⟨n,hn,hh⟩ := h.flip.descends
  obtain ⟨b,hb⟩ := h.data.choose_spec.profile
  exact Duets.band h.toLargerSide hb (ceiling h.toLargerSide hb
    (dual_limit hm (.inl hg) hh (fun _ hp=>(hn.sign_R (hn.upper.trans hp)).2.mpr hp))).le

end Chambers.Ascend.Duets.OneEach