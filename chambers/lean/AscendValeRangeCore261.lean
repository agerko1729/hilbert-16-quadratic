import AscendValeBright261
import AscendValeOuter261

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

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

variable {J c R : ℝ}
def Down (p : Params) (m : Plane) (c J : ℝ) :=
  c<J ∧ Core p m J ∧ ∀ t∈Ioc c J,δ p m t<0

theorem Core.stays (h : Core p (vertex p) J) (hg : Mark p) (ha : Pin p (vertex p) a) :
    ∀ᶠ z in 𝓝 (code p),Core (form z) (a z) J := by
  have hi := hg.toArea.toIndex
  have hd : δ (form (code p)) (a (code p)) J<0 := by simpa [ha.point] using h.2.2
  have ht : ∀ᶠ z in 𝓝 (code p),∀ s∈Icc 0 J,0<s → HasRay (form z).field (a z) s := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hu : ContinuousAt (fun t : Patch × ℝ => (t.2,t.1)) (code p,s) := by fun_prop
    rcases hs.1.eq_or_lt with he|he
    · subst s
      obtain ⟨H⟩ := (point_trace hg).sectionFlow
      filter_upwards [hu.eventually (Germ.physical hg ha H)] with t ht hp using (ht hp).1
    filter_upwards [hu.eventually (echoes hi ha hg.zero (h.2.1 s ⟨he,hs.2⟩)).2] with t ht _ using ht
  filter_upwards [ht,(echo_cont hi ha hg.zero (h.2.1 J ⟨h.1,le_rfl⟩)).eventually_mem (Iio_mem_nhds hd)]
    with z ht hg
  exact ⟨h.1,fun s hs=>ht s (Ioc_subset_Icc_self hs) hs.1,hg⟩

theorem down_range (h : 0≤c) (hR : c<R) (hs : ∀ s∈Ioc 0 c, HasRay p.field m s)
    (ht : ∀ᶠ s in 𝓝[>] c,HasRay p.field m s ∧ δ p m s<0) :
    ∃ J<R, Down p m c J := by
  obtain ⟨v,hv,hV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨J,hJ,hJ'⟩ := exists_between (lt_min hv hR)
  have he (t : ℝ) (ht : t∈Ioc c J) : HasRay p.field m t ∧ δ p m t<0 :=
    hV ⟨ht.1,ht.2.trans_lt (hJ'.trans_le (min_le_left ..))⟩
  refine ⟨J,hJ'.trans_le (min_le_right ..),hJ,⟨h.trans_lt hJ,?_,(he _ ⟨hJ,le_rfl⟩).2⟩,fun s hs=>(he s hs).2⟩
  intro s hh
  rcases le_or_gt s c with hl|hl
  · exact hs _ ⟨hh.1,hl⟩
  exact (he _ ⟨hl,hh.2⟩).1

theorem first_range (h : Cross p m c) (ht : deriv (δ p m) c<0) (hr : c<R) :
    ∃ J<R, Down p m c J := by
  have hd := FourCycles.Confinement.disk_return h.periodic h.surrounds h.zero
    (FourCycles.Confinement.horiz p) h.ray.pos h.launch_mem
  apply down_range h.ray.pos.le hr hd
  have hz : δ p m c=0 := sub_eq_zero.mpr h.fix
  have hg : 0<deriv (fun t=> -δ p m t) c := by simpa using neg_pos.mpr ht
  have hw : ContinuousAt (fun t:ℝ=>((model p,m),t)) c := by fun_prop
  filter_upwards [(hw.eventually (road h.zero h.ray).2).filter_mono nhdsWithin_le_nhds,
    after_rise (by simp [hz]) hg] with t ht hd
  exact ⟨by simpa [model_field] using ht,neg_pos.mp hd⟩

theorem second_range (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0)
    (hs : 5<Focused.strength p) (hr : 0<R) : ∃ J<R, Down p (vertex p) 0 J := by
  have ht := point_trace h
  obtain ⟨H⟩ := ht.sectionFlow
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
  let P := order ht (F6 _ hd) (h.second hz hs).ne
  have hc : P.c<0 := mul_neg_of_pos_of_neg (by have := ht.wpos;positivity) (h.second hz hs)
  obtain ⟨a,ha⟩ := pin h
  have hg : ContinuousAt (fun t:ℝ=>(t,code p)) 0 := by fun_prop
  apply down_range le_rfl hr (by simp)
  filter_upwards [(hg.eventually (Germ.physical h ha H)).filter_mono nhdsWithin_le_nhds,
    FourCycles.Confinement.Hopf.outer_sign P ht H,self_mem_nhdsWithin] with r hw hd hr
  obtain ⟨hh,he⟩ := hw hr
  simp only [form_code,ha.point,Germ.gap,Function.comp_apply,Germ.args,Germ.mark,Germ.coord,
    Germ.cap_back,input_base ha] at hh he
  exact ⟨hh,he.trans_lt (mul_neg_of_pos_of_neg hr (neg_of_mul_pos_left hd hc.le))⟩

end Chambers.Ascend.Basin.Vale
