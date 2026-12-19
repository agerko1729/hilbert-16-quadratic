import SkiesJetRoute261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
variable {w:Data} {f:Coeff} {p C t:ℝ}
theorem Signal.active (h:Signal w) (hv:Sheet w):0<J w ∧ lip w≤a w:=by
  obtain ⟨u,hu,G,hG⟩:=h
  have ht:=at_neg hv.h hu
  have hr:=at_roots hv.h u
  have hh:= (strong hr ht hG).resolve_right (fun he=>hv.hs.not_gt he.1)
  have he:=hh.2.2.1
  rw [low_val hr] at he
  change 0<w.C*tr (atRate w u).f w.q+w.C*b w*Median.u w*J w at he
  have hg:0<w.C*b w*Median.u w*J w:=by rw [at_rate hv.h] at he;linarith only [he,hu]
  refine ⟨pos_of_mul_pos_right hg (mul_pos (mul_pos hv.h.hC (posB hv.h)) (posU hv.h)).le,?_⟩
  by_contra! hn
  have hd:ell w<0:=by rw [coeff hv.h];exact mul_neg_of_pos_of_neg (mul_pos hv.h.hC (span_pos hv.h)) (hv.low_neg (.inl hn))
  exact (show Signal w from ⟨u,hu,G,hG⟩).not_dry ⟨hv,hd,out_weak hv.h hv.hs hv.ht (.inr ⟨hd,hv.saddle_neg hn⟩)⟩
namespace Patch
variable {x y:Patch}
theorem turns_near {X:Type*} [TopologicalSpace X] {x:X} {F:X→Data} (hg:ContinuousAt (fun y=>(F y).f) x)
    (hm:ContinuousAt (fun y=>(F y).q) x) (ht:Turns (F x)):∀ᶠ y in 𝓝 x,Turns (F y):=by
  have ha:ContinuousAt (fun y=>tr (F y).f (F y).q) x :=
    (show Continuous (fun q:Coeff×Plane=>tr q.1 q.2) by unfold tr;fun_prop).continuousAt.comp
      (f:=fun y=>((F y).f,(F y).q)) (hg.prodMk hm)
  have hb:ContinuousAt (fun y=>det (F y).f (F y).q) x :=
    (show Continuous (fun q:Coeff×Plane=>det q.1 q.2) by unfold det;fun_prop).continuousAt.comp
      (f:=fun y=>((F y).f,(F y).q)) (hg.prodMk hm)
  exact (ha.pow 2).eventually_lt (continuousAt_const.mul hb) ht
theorem kept (hx:Sheet (model p x C)) (hr:Route f (model p x C)):
    ∀ᶠ y in 𝓝 x,Route f (model p y C):=by
  obtain ⟨t,ht,ha,hb⟩:=hr
  let F:=fun y=>atRate (model p y C) t
  have hv:=turns_near (F:=F) (field_ct p C t).continuousAt (sheet_ct hx).snd.fst
    ((lit ha (at_neg hx.h ht)).turns (at_roots hx.h t))
  filter_upwards [sheet_near hx,hv,((field_ct p C t).tendsto x).eventually (joined_close hb.target_mem)] with y hy hu he
  exact ⟨_,ht,transfer ha (at_roots hy.h t) hu he,hb.trans he⟩
theorem route_joins (hc:0<C) (hy:y∈reached true p C x) (h:Route f (model p x C)):Route f (model p y C):=by
  let F:=fun z:region true p C=>Route f (model p z.1 C)
  have hl:IsLocallyConstant F:=by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro u
    have hu:=(u.2.1.good hc).1
    have hv:Signal (model p u.1 C):=u.2.2
    obtain ⟨g,hg⟩:=hv.route hu
    filter_upwards [(continuous_subtype_val.tendsto u).eventually (kept hu hg)] with v hv
    exact propext ⟨fun h=>hg.prepend (Route.join h (v.2.1.good hc).1 hv),fun h=>hv.prepend (Route.join h hu hg)⟩
  have he:=mk_eq_of_joined hy.joined_subtype
  exact (hl.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent).mp h
end Patch
theorem Signal.strict (h:Signal w) (hv:Sheet w):lip w<a w:=by
  have he:=(h.active hv).2
  apply he.lt_of_ne
  intro hh
  let y:=Patch.point w
  have hs:Patch.model (w.k-1) y w.C=w:=Patch.model_point hv
  obtain ⟨f,hf⟩:=h.route hv
  let g:=fun t:ℝ=>(t,y.2)
  have ht:Tendsto g (𝓝[<] y.1) (𝓝 y):=((continuous_id.prodMk continuous_const).tendsto y.1).mono_left nhdsWithin_le_nhds
  have hi:∀ᶠ t in 𝓝[<] y.1,t<y.1:=self_mem_nhdsWithin
  have ha:Sheet (Patch.model (w.k-1) y w.C):=by rwa [hs]
  obtain ⟨t,ht',hr,hu⟩:=(hi.and (ht.eventually ((Patch.sheet_near ha).and (Patch.kept (f:=f) ha (by rwa [hs]))))).exists
  have hl:=(hu.signal.active hr).2
  rw [show lip (Patch.model (w.k-1) (g t) w.C)=lip (Patch.model (w.k-1) y w.C) from rfl,hs,hh] at hl
  have hj:a w=w.C*(y.1-1):=by nth_rw 1 [←hs];exact cut_a ..
  rw [hj,Patch.model,cut_a] at hl
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right ht' 1) hv.h.hC).not_ge hl
end Chambers.Skies.Median.Jet