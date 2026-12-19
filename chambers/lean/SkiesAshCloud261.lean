import SkiesAshGraft261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

open Larch (Floats)
variable {V:ℝ→Deck} {F:ℝ→Patch} {s T:ℝ}
structure Clear (v:Deck) (p:Params):Prop where
  act:Proper v p
  tree:Bank p
  bright:Bright p
  grade:Ascend.Shelf.grade p=0
  power:5<Focused.strength p
  clean:Hopf.Clean (model p) (vertex p)
def Meets (f:Coeff):=∃v p,Clear v p∧Nurse f p
theorem Graft.grows (h:Graft v p) (hv:Floats p) (hg:0≤grade p):Sap v p∨Clear v p:=by
  obtain ⟨g⟩:=hv.tight (h.tree.cool h.sunny.1 h.sunny.2) v
  rcases hg.eq_or_lt with he|he
  · right
    obtain ⟨w,hw⟩:=h.act.install
    obtain ⟨k⟩:=passage hw
    refine ⟨h.act,h.tree,h.sunny,he.symm,g.strong he.symm,quiet h.tree h.act (k.clear (hw.eq.symm ▸ h.safe)) ?_⟩
    intro G hG
    obtain ⟨x,hx⟩:=turn h.tree.toRest hG
    exact (g.blank he.ge).2 x hx
  obtain ⟨hc,hd⟩:=g.all_down he
  exact .inl ⟨h.grove he,hc,hd,h.safe⟩
theorem around (h:Sap (V s) (form (F s))) (ht:Deck.Flow V F s):
    ∀ᶠt in 𝓝 s,Graft (V t) (form (F t))→Sap (V t) (form (F t)):=by
  obtain ⟨w,hw⟩:=h.proper.install
  have he:=Larch.outer_near (h.outer hw)
  rw [←hw.pin_eq] at he
  have hu:=ht.pin_cont h.proper.2.2.1.ne' h.tree.left
  have hg:ContinuousAt (fun t=>grade (form (F t))) s:=(Larch.cont h.tree.toRest.toSun).2.2.comp_of_eq ht.z rfl
  filter_upwards [hu.eventually he,hg.eventually_const_lt h.rise] with t hz hr hh
  obtain ⟨u,hu⟩:=hh.act.install
  rw [hu.pin_eq] at hz
  obtain ⟨hf,hc⟩:=hz hu.h.zn.2.1 hu.weak
  exact (hh.grove hr).of_few hu hf hc
theorem cross (h₀:Sap (V 0) (form (F 0))) (h:Nurse f (form (F 0))) (ht:0≤T)
    (he:∀t∈Icc 0 T,Deck.Flow V F t∧Graft (V t) (form (F t))) (hg:grade (form (F T))≤0):Meets f:=by
  by_contra hn
  have hh:∀t∈Icc 0 T,Sap (V t) (form (F t))∧Nurse f (form (F t)):=by
    apply Duets.forever (Q:=fun t=>Sap (V t) (form (F t))∧Nurse f (form (F t))) ⟨h₀,h⟩
    · intro t ht hs
      obtain ⟨hc,hg⟩:=he t ht
      have hk:ContinuousAt (fun t=>tag (form (F t))) t:=(tag_ct hg.tree.toRest.toSun).comp hc.z
      filter_upwards [around hs.1 hc,hk.eventually (holds.next hs.2 (bloom hs.1))] with y hy hj hu
      have hv:=hy (he y hu).2
      exact ⟨hv,hj (bloom hv).1⟩
    intro t ht hv
    obtain ⟨hc,hg⟩:=he t (Ioc_subset_Icc_self ht)
    have hu:∀ᶠs in 𝓝[<] t,Sap (V s) (form (F s))∧Nurse f (form (F s))∧Bright (form (F s)):=by
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      obtain ⟨ha,hb⟩:=hv s (Ioo_subset_Ico_self hs)
      exact ⟨ha,hb,(he _ ⟨hs.1.le,hs.2.le.trans ht.2⟩).2.sunny⟩
    have hz:=hc.z.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t))
    have hM:Nurse f (form (F t)):=isClosed_closure.mem_of_tendsto ((tag_ct hg.tree.toRest.toSun).tendsto.comp hz) (hu.mono fun _ h=>h.2.1)
    have hF:Floats (form (F t)):=mem_closure_of_tendsto hz (hu.mono fun _ h=>⟨h.2.2.1,_,h.1⟩)
    have hG:0≤grade (form (F t)):=ge_of_tendsto ((Larch.cont hg.tree.toRest.toSun).2.2.tendsto.comp hz) (hu.mono fun _ h=>h.1.rise.le)
    exact ⟨(hg.grows hF hG).resolve_right (fun h=>hn ⟨_,_,h,hM⟩),hM⟩
  exact (hh T ⟨ht,le_rfl⟩).1.rise.not_ge hg
theorem lower (h:Sap v p) (hb:Bright p) (hm:Nurse f p):Meets f:=by
  obtain ⟨a,y,hc⟩:=h.afford
  obtain ⟨u,x,hu⟩:=Larch.floor (show Larch.Stop (Nurse f) a v p y from ⟨hc,h,hm⟩)
  obtain ⟨z,T,hT,hS,hn,hf,hg⟩:=pick hu (hb.same h.proper.1 hu.act.1)
  refine cross (V:=v.lower) (F:=Larch.Dent.drop v z) (by rwa [v.back_lower,Larch.Dent.drop_zero]) (by rwa [Larch.Dent.drop_zero]) hT.le (fun t ht=>⟨?_,hf t ht⟩) hg.le
  have hc:=v.lower_cont (p:=p) t
  refine ⟨hc.k,hc.q,hc.s,?_⟩
  exact ((Larch.Dent.drop_ct v).comp (f:=fun t:ℝ=>(z,t)) (continuous_const.prodMk continuous_id)).continuousAt
end Chambers.Skies.Median.Haven.Ash