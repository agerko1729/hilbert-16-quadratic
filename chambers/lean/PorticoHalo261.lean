import PorticoTorch261
import NeutralDense261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open FourCycles.Confinement (HasRay sink_sign)
open Hinge.Pier (Yard)
local notation "δ" => FourCycles.Confinement.delta
variable {m:Plane}
def Halo (f:Coeff) (m:Plane) (y:ℝ):=0<y∧(∀r∈Ioc 0 y,HasRay (field f) m r) ∧ δ (field f) m y>0
theorem Halo.stays (h:Halo f m y) (hz:vel f m=0) (ht:tr f m=0) (hd:0<det f m):
    ∀ᶠ v:Coeff×Plane in 𝓝 (f,m), vel v.1 v.2=0→Halo v.1 v.2 y:=by
  have he:=(field_eval f m).trans hz
  have hs:∀ᶠ v:Coeff×Plane in 𝓝 (f,m), ∀s∈Icc 0 y,vel v.1 v.2=0→0<s→HasRay (field v.1) v.2 s:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    rcases hs.1.eq_or_lt with eh|eh
    · subst s
      have hu:=Hopf.zeroTrace ht hd
      obtain ⟨H⟩:=hu.sectionFlow
      have hj:=((Hopf.params.comp continuous_fst).prodMk continuous_snd).tendsto ((f,m),(0:ℝ))
      filter_upwards [hj.eventually (FourCycles.Confinement.Hopf.hasRay H hu)] with z hh hv hg
      exact hh ((field_eval _ _).trans hv) hg
    filter_upwards [(Ascend.Basin.Vale.passes he (h.2.1 _ ⟨eh,hs.2⟩)).2] with z hz _ _ using hz
  have hc:ContinuousAt (fun v:Coeff×Plane=>δ (field v.1) v.2 y) (f,m):=
    (Ascend.Basin.Vale.passes he (h.2.1 _ ⟨h.1,le_rfl⟩)).1.continuousAt.comp_of_eq (show ContinuousAt (fun v:Coeff×Plane=>(v,y)) (f,m) by fun_prop) rfl
  filter_upwards [hs,hc.eventually_const_lt h.2.2] with z hj hv he
  exact ⟨h.1,fun s hs=>hj s (Ioc_subset_Icc_self hs) he hs.1,hv⟩


lemma Hearth.yard (h:Hearth f m):Yard f m:=by
  have hv:=h.dir (1,0) (by simp)
  refine ⟨h.room,⟨(field_eval ..).trans h.room.zero,?_⟩,by simpa [Hinge.spin,Affine.wedge,act] using hv⟩
  rw [field_trace,field_det,h.flat];linarith only [h.room.det]
lemma yard_dir (h:Yard f m):Hinge.Direct f m:=fun _ hv=>
  pos_of_mul_pos_right ((Wheel.Wash.focus h.2.1).sign hv) h.2.2.le
lemma Halo.hit (h:Halo f 0 y) (hi:Yard f 0) (ht:tr f 0<0):∃x,Hit f x:=by
  have hu:=sink_sign ⟨hi.2.1,(field_trace ..).trans_lt ht⟩
  obtain ⟨a,ha,hv⟩:=((hu.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT h.1)).exists
  obtain ⟨t,ht,he,_⟩:=FourCycles.One.Stable.find_cross true (f:=gap f) hv.2
    (fun _ hr=>((h.2.1 _ ⟨hv.1.trans_le hr.1,hr.2⟩).regular hi.2.1.1).1.sub analyticAt_id)
    ⟨(ha (h.2.1 _ ⟨hv.1,hv.2.le⟩)).le,h.2.2.le⟩
  exact ⟨t,h.2.1 _ ⟨hv.1.trans_le ht.1,ht.2⟩,he⟩
lemma Halo.touched (h:Halo f 0 y) (hi:Yard f 0) (ht:tr f 0<0):
    ∃K,(field f).PeriodicOrbit K ∧ FourCycles.Surrounds K 0:=by
  obtain ⟨x,hx⟩:=h.hit hi ht
  obtain ⟨G,_,hG⟩:=hx.1.orbit hi.2.1.1 (sub_eq_zero.mp hx.2)
  exact ⟨G,hG.periodic,hi.1.surround hG.periodic⟩
def Ruddy (f:Coeff):=vel f 0=0 ∧ tr f 0<0
def ClearSky (f:Coeff):=Yard f 0 ∧ ¬circuit f ∧ Tests.Forced f 0
lemma warm_sky (h:Hearth f 0) (hc:¬circuit f) (hh:Halo f 0 y):∀ᶠg in 𝓝 f,Ruddy g→ClearSky g:=by
  have hm:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  have he:∀ᶠg in 𝓝 f,vel g 0=0→Yard g 0 ∧ Halo g 0 y:=by
    filter_upwards [(hm.tendsto f).eventually h.yard.near,(hm.tendsto f).eventually (hh.stays h.room.zero h.flat h.room.det)] with g hu hv he
    exact ⟨hu he,hv he⟩
  filter_upwards [eventually_eventually_nhds.mpr he,Limit.simple_no_circuit h.room.simple h.room.inf hc] with g hi hc hg
  refine ⟨(hi.self_of_nhds hg.1).1,hc,?_⟩
  filter_upwards [hi,((Zeros.tr_continuous.comp hm).continuousAt (x:=g)).eventually_lt_const hg.2] with k hk hh he
  exact (hk he).2.touched (hk he).1 hh
lemma ClearSky.claim (h:ClearSky f) (ht:Ruddy f) (hf:f∉U):Rock.Marina.Claim f 0:=by
  have ha:=h.1.1.nobad ht.2.ne
  have hb:=h.1.1.inf
  have hn:neutral f:=by
    by_contra hh
    exact hf ((regular_iff _).mpr (by rintro (e|e|e|e);exact ha e;exact hb e;exact hh e;exact h.2.1 e))
  exact ⟨h.1.2.1,ht.2.ne,hn,h.2.2.robust ha hb h.2.1 (fun _ hi=>h.1.1.surround hi)⟩
end Chambers.Portico
