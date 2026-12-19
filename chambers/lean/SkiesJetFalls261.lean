import SkiesJetPath261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
def Linked (w:Data):=∃z,Sheet z ∧ Low z ∧ Lane 1 w z
theorem Linked.prepend {w z:Data} (h:Linked w) (he:Lane 1 z w):Linked z:=by
  obtain ⟨v,hv,ht,hg⟩:=h;exact ⟨v,hv,ht,he.trans hg⟩
theorem Linked.low {w:Data} (h:Sheet w) (hl:Low w):Linked w:=⟨w,h,hl,JoinedIn.refl (h.below hl)⟩
theorem Linked.lift {w:Data} (h:Linked w):Lifted 1 w:=h.choose_spec.2.2.source_mem
namespace Patch
variable {p C:ℝ} {x y:Patch}
theorem Base.edge (hx:Base p x) (hc:0<C) (ho:hx.table.Opened) (hb:h p x=x.2.1):
    Linked (model p x C):=by
  let w:=model p x C
  have hs:Sheet w:=hx.table.model_sheet hc ho
  have hm:lip w=a w:=by
    have he:=margin hs.h
    rw [hb,sub_self,mul_zero] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs.h.posK.ne')).symm
  have hf:Lifted 1 w:=by
    have hk:Hopf.Clean w.f w.q:=hx.table.edge hx.aligned hc ho hb
    apply raised hs.h (weak_turns hs.h hs.ht) one_ne_zero (by rw [hs.ht,mul_zero]) _ _ hk.nocircuit
    · intro _;rw [coeff hs.h];exact (mul_neg_of_pos_of_neg (mul_pos hc (span_pos hs.h)) (weak_edge hs hm.symm)).ne
    rintro ⟨z,T,hz,_⟩;exact hk.no_orbit _ _ hz
  let f:=fun t:ℝ=>(t,x.2)
  have ht:Tendsto f (𝓝[<] x.1) (𝓝 x):=((continuous_id.prodMk continuous_const).tendsto x.1).mono_left nhdsWithin_le_nhds
  have hi:∀ᶠ t in 𝓝[<] x.1,t<x.1:=self_mem_nhdsWithin
  obtain ⟨t,ht',hr,hu⟩:=(hi.and (ht.eventually ((sheet_near hs).and (sheet_join hs hf)))).exists
  refine ⟨_,hr,.inl ?_,hu⟩
  rw [show lip (model p (f t) C)=lip w from rfl,hm]
  unfold w model;rw [cut_a,cut_a];exact mul_lt_mul_of_pos_left (sub_lt_sub_right ht' _) hc
theorem Border.falls {e:Bool} (hx:Border e p x) (hc:0<C) (ht:L p x<0):Linked (model p x C):=by
  have hr:=hx.toBase.of_mark hc hx.opens
  by_cases ho:hx.toBase.table.Opened
  · have hb:h p x=x.2.1:=le_antisymm
      (le_of_not_gt (fun he=>hx.out ⟨hx.toBase,ho,he,ht⟩)) hx.time
    exact hx.toBase.edge hc ho hb
  apply Linked.low hr
  right;exact le_of_not_gt (mt (hx.toBase.table.opened hc).mpr ho)
theorem falls (hc:0<C) (hx:x∈region false p C):Linked (model p x C):=by
  obtain ⟨y,hy,h⟩:=exit hc hx
  have he:L p y<0:=h.merit.lt_of_ne (fun he=>by have ht:=h.live;simp [key,size,he] at ht)
  have hg:=h.falls hc he
  obtain ⟨z,hz,hj⟩:=((mem_closure_iff_frequently.mp hy).and_eventually
    (sheet_join (h.toBase.of_mark hc h.opens) hg.lift)).exists
  have hv:Lane 1 (model p x C) (model p z C):=
    sheet_maps (A:=region false p C) (fun t ht=>⟨(ht.1.good hc).1,Dry.lifted ht.2⟩) hz
  exact hg.prepend (hv.trans hj.symm)
end Patch
open Patch (point)
theorem dry_falls {w:Data} (h:Dry w):Linked w:=by
  have hv:=h.1
  by_cases ht:Low w
  · exact Linked.low hv ht
  have he:lip w≤a w:=le_of_not_gt (fun he=>ht (.inl he))
  have hj:0<J w:=lt_of_not_ge (fun he=>ht (.inr he))
  have hc:=hv.h.hC
  have hp:=Patch.model_point hv
  rcases he.eq_or_lt with he|he
  · have hr:=Patch.basis hv he.le
    have hs:=Patch.margin (hr.root hc)
    rw [hp,he,sub_self,mul_zero] at hs
    have ht:=sub_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left (mul_pos (rise_pos hv.h) hc).ne')
    have hu:hr.table.Opened:=(hr.table.opened hc).mpr (by rwa [←hr.identity,hp])
    have hi:=hr.edge hc hu ht
    rwa [hp] at hi
  have hj:point w∈Patch.region false (w.k-1) w.C:=
    ⟨Patch.state hv he hj h.2.1,by rwa [hp]⟩
  have hi:=Patch.falls hc hj;rwa [hp] at hi
end Chambers.Skies.Median.Jet