import AscendValeRise261
import AscendValeResolution261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Bautin.Sky.Press (Gains V stroke bill inward)
variable {a : Patch → Plane} {F : Patch × ℝ → Patch} {d : Base} {J I c : ℝ}
variable {b : Bool} {f : Coeff}

variable {i : ℝ}

def Lifted (f : Coeff) (b : Bool) := ∃ p,Gate f b p ∧ 0<Shelf.grade p

open FourCycles One.Stable Confinement in
theorem inner_contact (h : Mark p) (hI : I∈Ioo 0 J)
    (hC : Core p (vertex p) J) (hD : 0<δ p (vertex p) I) : Contact p := by
  have hh (r : ℝ) (hr : r∈Icc I J) := hC.2.1 _ ⟨hI.1.trans_le hr.1,hr.2⟩
  obtain ⟨u,hu,hfix,hd⟩ := find_cross false (f:=δ p (vertex p)) hI.2
    (fun r hr => ((hh r hr).regular h.zero).1.sub analyticAt_id) ⟨hD.le,hC.2.2.le⟩
  exact ⟨u,⟨h.zero,h.range.1,hh u hu,sub_eq_zero.mp hfix⟩,hd⟩

theorem land_raise {g : ℝ→Patch} (hg : Continuous g) (h₀ : g 0∈dock f b) (hs : 0<s)
    (he : ∀ t∈Ioo 0 s, Win (form (g t)) ∧ side (form (g t)) b)
    (hi : Index (form (g s))) (hz : depth (g s)=0) (hI : I∈Ioo 0 J)
    (hC : Core (form (g s)) (vertex (form (g s))) J) (hD : 0<δ (form (g s)) (vertex (form (g s))) I) :
    Gate f b (form (g s)) ∧ 0<Shelf.grade (form (g s)) := by
  have hv (t : ℝ) (ht : t∈Ioo 0 s) : g t∈dock f b :=
    travel_dock h₀ ht.1.le hg.continuousOn (fun _ hr=>he _ ⟨hr.1,hr.2.trans_lt ht.2⟩)
  have hh : g s∈closure (dock f b) := by
    apply mem_closure_of_tendsto ((hg.tendsto s).mono_left (nhdsWithin_le_nhds (s:=Iio s)))
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht using hv t ht
  have ha := port hi hz hh
  exact ⟨ha,(inner_contact ha.toMark hI hC hD).grows ha.toMark⟩

theorem Proceed.high_quintic (h : Proceed p a (straight (raise i)) 0 J) (hg : Gate f b p)
    (hz : Hopf.first (model p) (vertex p)=0) (h₅ : 5<Focused.strength p)
    (hi : 0 < i) (hs : Seat p b (raise i)) (ha : Pin p (vertex p) a)
    (hJ : Core p (vertex p) J) (hc : (0,code p)∈closure (roadbed f b a J)) :
    ∃ q, Gate f b q ∧ 0<Shelf.grade q ∧ (p.C<0→q.C<0) := by
  let F := straight (raise i)
  have he := (Germ.true_sink hg.toMark ha).and ((hJ.stays hg.toMark ha).and
    ((Under.of_core (b:=b) hg.toMark.toArea hg.toMark.range.1 hg.toMark.positive ha).and (bud_near hg.toMark ha)))
  rw [←straight_start (raise i) (code p)] at he
  have hw := ((straight_reg (raise i) (code p,0)).continuousAt.eventually he).and (hs.straight hg.toMark.toArea)
  have hv : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((0,code p),0) := by fun_prop
  have hk := across (h.and ((hv.eventually hw).and (raise_bright hg.toMark ha h₅ hz hi)))
  have hd : Tendsto (fun z : ℝ × Patch => (z,liftTime i z.2)) (𝓝 (0,code p)) (𝓝 ((0,code p),0)) := by
    have hh : ContinuousAt (fun z : ℝ × Patch => (z,liftTime i z.2)) (0,code p) :=
      continuousAt_id.prodMk ((time_reg hg.toMark hi).comp_of_eq (continuousAt_snd (p:=((0:ℝ),code p))) rfl)
    simpa only [liftTime_start hg.toMark] using hh.tendsto
  have hsign : ∀ᶠ z : ℝ × Patch in 𝓝 (0,code p),p.C<0 → z.2.1.2<0 := by
    by_cases hp : p.C<0
    · have hf : ContinuousAt (fun z : ℝ × Patch => z.2.1.2) (0,code p) := by fun_prop
      exact (hf.eventually_mem (Iio_mem_nhds hp)).mono fun _ h _=>h
    exact Eventually.of_forall fun _ h=>(hp h).elim
  obtain ⟨z,⟨H,hsign⟩,hd,htr,u,hu,hc,hr⟩ := mem_closure_iff_nhds.mp hc _ ((hd.eventually hk).and hsign)
  let S:=liftTime i z.2
  let g:=fun t=>F (z.2,t)
  have hA : 0<z.2.2.1 := hd.2.1.2.1.pos
  have hS : 0<S := time_pos hA hi (dock_depth hd)
  have hI : z.1∈Ioo 0 J := hu ▸ ⟨u.mid.ray.pos,hc⟩
  have hh (t : ℝ) (ht : t∈Ioo 0 S) : Under (form (g t)) (a (g t)) z.1 J := by
    obtain ⟨_,⟨⟨he,hJ,hm,_⟩,hs⟩,hp⟩ := H t (Ioo_subset_Icc_self ht)
    have htr := (he (time_below hA hi ht.2)).2
    exact hm _ _ hI (hp (hu ▸ u.mid) ht.1) hJ htr (hs ht.1 hd.2.2)
  have hw (t : ℝ) (ht : t∈Ioo 0 S) : Win (form (g t)) ∧ side (form (g t)) b := by
    obtain ⟨he,⟨⟨_,hj,_,_⟩,hs⟩,_⟩ := H t (Ioo_subset_Icc_self ht)
    have hm : Midway a F z.2 t z.1 J := fun _ hv=>hh _ ⟨hv.1,hv.2.trans_lt ht.2⟩
    exact ⟨(he u hu hc hr hd.2.1.1 hd.2.1.2.1 htr ht.1 _ hm hj).win,hs ht.1 hd.2.2⟩
  obtain ⟨_,⟨⟨_,hj,_,hl⟩,_⟩,hp⟩ := H S ⟨hS.le,le_rfl⟩
  have h₀ : g 0∈dock f b := by simpa [g,F] using hd
  have he : depth (g S)=0 := time_depth hA hi
  obtain ⟨hv,hv'⟩ := hl he
  have hp := hp (hu ▸ u.mid) hS
  change a (g S)=vertex (form (g S)) at hv'
  have H := land_raise (g:=g) (by unfold g F straight;fun_prop) h₀ hS hw hv.toIndex he hI
    (by rw [←hv'];exact hj) (by rw [←hv'];exact hp)
  exact ⟨_,H.1,H.2,hsign⟩

theorem Proceed.quintic (h : Proceed p a (straight (raise i)) 0 J) (hg : Gate f b p)
    (hz : Hopf.first (model p) (vertex p)=0) (h₅ : 5<Focused.strength p)
    (hi : 0 < i) (hs : Seat p b (raise i)) (ha : Pin p (vertex p) a)
    (hJ : Core p (vertex p) J) (hc : (0,code p)∈closure (roadbed f b a J)) : Lifted f b := by
  obtain ⟨q,hq,hh,_⟩ := h.high_quintic hg hz h₅ hi hs ha hJ hc
  exact ⟨q,hq,hh⟩

theorem Gate.lower_quintic (h : Gate f b p) (hc : p.C<0) (hz : Hopf.first (model p) (vertex p)=0)
    (h₅ : 5<Focused.strength p) : Lifted f b := by
  obtain ⟨J,hj,he⟩ := h.quintic hz h₅
  obtain ⟨a,ha⟩ := pin h.toMark
  obtain ⟨i,hi,hs⟩ := h.raises
  have ht := (straight_track h.toMark.toArea (raise_gain p hi.1)).proceed (c:=0) (J:=J) ha hc
  exact ht.quintic h hz h₅ hi.1 hs ha hj.2.1 (he a ha)

end Chambers.Ascend.Basin.Vale
