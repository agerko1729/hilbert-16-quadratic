import AscendValeBeacon261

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

open Peak (tail tail_le)
variable {E i : ℝ} {h : Peak p E}

theorem Beacon.advance (he : Beacon p a d c J) (hg : Area p) (ha : Pin p m a) (hr : Cross p m c)
    (hJ : Down p m c J) (ht : p.field.trace m<0) (hp : 0<p.field.det m)
    (hs : Seat p b d) (hf : Proceed p a (straight d) c J) :
    ∀ᶠ z : (ℝ × Patch) × ℝ in 𝓝 ((c,code p),0),z.1∈roadbed f b a J → 0≤z.2 →
      Win (form (straight d (z.1.2,z.2))) := by
  obtain ⟨L,hL,hl,I,hI⟩ := he
  have hw := build (b:=b) hg hr.pos hp ha ht hr.zero hL hJ.2.1 hl
  rw [←straight_start d (code p)] at hw
  have hk := ((straight_reg d _).continuousAt.eventually hw).and (hs.straight hg)
  have hv : ContinuousAt (fun z : (ℝ × Patch) × ℝ => (z.1.2,z.2)) ((c,code p),0) := by fun_prop
  filter_upwards [hf,across (hI.and (hv.eventually hk))] with z hz hw hh ht
  obtain ⟨hh,htr,t,hc,hl,hr⟩ := hh
  rcases ht.eq_or_lt with he|he
  · rw [←he,straight_start];exact hh.2.1
  have heq : echo a z.1=0 := by
    unfold echo;rw [←hc];exact sub_eq_zero.mpr t.mid.fix
  have hm : Midway a (straight d) z.1.2 z.2 (I z.1.1) J := by
    intro s hs
    obtain ⟨hi,hb,hv⟩ := hw s (Ioc_subset_Icc_self hs)
    obtain ⟨hu,hp⟩ := hi hs.1 heq
    exact hb _ hu hp (hv hs.1 hh.2.2)
  exact (hz t hc hl hr hh.2.1.1 hh.2.1.2.1 htr he _ hm (hm _ ⟨he,le_rfl⟩).core).win

theorem peak_road (u : h.Hold) (hj : Down h.chart h.src u.c J) (ha : Pin h.chart h.src a)
    (hb : ∀ᶠ n in tail,side (fit p (h.v n)) b) :
    ∀ᶠ n in tail,((h.nests n).c,code (fit p (h.v n)))∈roadbed (model p) b a J := by
  filter_upwards [hb,ha.peak,held_top u hj,u.cc.eventually (Iio_mem_nhds hj.1)] with n hb ht hr he
  have hw := h.members n
  refine ⟨⟨hw.2.2.1,⟨hw.2.2.1.target_mem,hw.2.2.2⟩,hb⟩,?_⟩
  change (fit p (h.v n)).field.trace (a (code (fit p (h.v n))))<0 ∧
    ∃ t : Stack (fit p (h.v n)) (a (code (fit p (h.v n)))), t.c=(h.nests n).c ∧ t.c<J ∧ J<t.r
  rw [ht]
  exact ⟨h.sink n,h.nests n,rfl,he,hr⟩


theorem fail_proceed (u : h.Hold) (hj : Down h.chart h.src u.c J) (ha : Pin h.chart h.src a)
    (ht : h.chart.field.trace h.src<0) (hb : ∀ᶠ n in tail,side (fit p (h.v n)) b)
    (hd : d.1<0) (he : 0≤d.2.1) (hs : Seat h.chart b d)
    (hp : deriv (δ h.chart h.src) u.c=0 → 0<lever h.chart a u.c d) :
    ¬Proceed h.chart a (straight d) u.c J := by
  intro hn
  have hf := Parcel.falls (freight h) u.valid u.cc
  have hk := (beacon h.range ha u.valid hj hf hp).advance (f:=model p) h.range ha u.valid hj ht h.positive hs hn
  obtain ⟨T,hT,hw⟩ := Motion.duration hk
  have hy := u.cc.prodMk_nhds ((freight h).fields.mono_left tail_le)
  apply h.obstruction (u:=fun n t=>h.v n+t • d) hT hd
  filter_upwards [hy.eventually hw,peak_road u hj ha hb] with n hk hr
  refine ⟨by simp,by fun_prop,fun t ht=>⟨rfl,?_,hk t ht hr ht.1⟩⟩
  exact (h.members n).2.1.trans (le_add_of_nonneg_right (mul_nonneg ht.1 he))

theorem peak_challenge {h : Peak p (footing p)} (u : h.Hold) (ht : h.chart.field.trace h.src<0) :
    ∃ J i, Down h.chart h.src u.c J ∧ i∈Ioo (0:ℝ) 1 ∧ ∀a,Pin h.chart h.src a →
      ¬(∀ᶠ d in 𝓝 (raise i),Proceed h.chart a (straight d) u.c J) := by
  obtain ⟨J,hJ⟩ := held_down u ht
  obtain ⟨b,i,hi,hs,hb⟩ := held_seat h
  refine ⟨J,i,hJ,hi,fun a ha hn=>?_⟩
  have hv : ∀ᶠ d in 𝓝 (raise i),deriv (δ h.chart h.src) u.c=0 →0<lever h.chart a u.c d := by
    by_cases he : deriv (δ h.chart h.src) u.c=0
    · exact ((lever_cont _ _ _).continuousAt.eventually_mem (Ioi_mem_nhds (lever_up h.range ha u.valid he hi.1))).mono
        fun _ h _=>h
    exact Eventually.of_forall fun _ hh=>(he hh).elim
  have hc : Continuous (fun t:ℝ=>(t,(1:ℝ),i)) := by fun_prop
  have hw := hc.continuousAt (x:=0) |>.eventually (hn.and (hs.stays.and hv))
  obtain ⟨t,⟨hg,hs,hv⟩,ht'⟩ := ((hw.filter_mono (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))).and self_mem_nhdsWithin).exists
  exact fail_proceed u hJ ha ht hb ht' zero_le_one hs hv hg
end Chambers.Ascend.Basin.Vale
