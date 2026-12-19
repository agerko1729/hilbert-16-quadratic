import HingeGustDraw261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
open Ascend.Basin.Peak (tail tail_le)
open Gust (Vec coeff raw power)
variable {p q:Vec} {G:Set Plane}

theorem has_low (hp:Weak f) (ht:0<Hopf.first f 0):∃x G,Low f x G:=by
  obtain ⟨y,hy⟩:=hp.2.2
  obtain ⟨a,hh⟩:=fall hp.1 hp.2.1 ht hy
  obtain ⟨x,hx,hj⟩:=(show Down f 0 from ⟨_,_,hh⟩).hit hp.1.axis.zero
  exact ⟨x,Hinge.low hp.1.axis.zero hx hj⟩
theorem transport_low {X:Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {B:Set X} {Y:X→Coeff} {z:X} (hc:ContinuousAt Y z) (hz:z∈closure B)
    (hl:Land (Y z)) (hm:∀s∈B,Weak (Y s) ∧ 0<Hopf.first (Y s) 0):
    ∃x,(x=0 ∨ ∃G,Low (Y z) x G) ∧
      ∃ᶠy in 𝓝 (z,x),y.1∈B ∧ ∃G,Low (Y y.1) y.2 G:=by
  obtain ⟨v,hv,he⟩:=mem_closure_iff_seq_limit.mp hz
  have ht:=he.mono_left tail_le
  have hw(i):=hm _ (hv i)
  choose a g hh using fun i=>has_low (hw i).1 (hw i).2
  let w:Fleet (Y z):=⟨Y∘v,hc.tendsto.comp ht,a,g,fun i=>(hw i).1.1,hh⟩
  have hd:∃x,(x=0 ∨ ∃G,Low (Y z) x G) ∧ Tendsto a tail (𝓝 x):=by
    rcases w.reaches hl with ⟨hy,_⟩|⟨x,G,ha,hx⟩
    · exact ⟨0,.inl rfl,hy⟩
    exact ⟨x,.inr ⟨G,hx⟩,ha⟩
  obtain ⟨x,hx,ha⟩:=hd
  exact ⟨x,hx,(ht.prodMk_nhds ha).frequently (Eventually.frequently (.of_forall (fun i=>⟨hv i,g i,hh i⟩)))⟩
theorem arrive (hl:p∈City) (hh:p∈closure Bad):
    ∃x r,0≤x ∧ x<r ∧ Sheet (raw p) r ∧ ∀y,x<y→∃ᶠq in 𝓝 p,Clip q y:=by
  obtain ⟨x,hx,hj⟩:=transport_low raw_cont.continuousAt hh hl (fun _ h=>⟨h.1,(jet _).symm ▸ bad_pos h⟩)
  have he:0≤x ∧ ∃r,x<r ∧ Sheet (raw p) r:=by
    rcases hx with rfl|⟨G,hx⟩
    · obtain ⟨R,hR,hr⟩:=short hl.axis.zero (flat ..) hl.room.det
      obtain ⟨r,hr',hr''⟩:=exists_between hR
      exact ⟨le_rfl,r,hr',fun y hy=>hr.self_of_nhds hl.axis.zero y ⟨hy.1,hy.2.trans_lt hr''⟩⟩
    exact ⟨hx.hit.1.pos.le,(sheet hl hx).widen hl hx.hit.1.pos⟩
  obtain ⟨ha,r,hr,hs⟩:=he
  refine ⟨x,r,ha,hr,hs,?_⟩
  intro y hy
  apply (continuous_fst.tendsto (p,x)).frequently
  refine (hj.and_eventually ((continuous_snd.continuousAt (x:=(p,x))).eventually_lt_const hy)).mono ?_
  rintro u ⟨⟨hu,G,hG⟩,hv⟩;exact ⟨hu,u.2,⟨hG.hit.1.pos,hv⟩,hG.hit.2⟩
theorem bad_limit (hl:p∈City) (hh:p∈closure Bad):0<power p:=by
  obtain ⟨x,r,_,hr,hs,hj⟩:=arrive hl hh
  exact warmed hl hs (hj r hr)
theorem catches (hb:Bright) (hl:p∈City) (hh:p∈closure Bad):p∈Bad:=by
  apply at_bad hh
  refine ⟨hl,flat ..,?_⟩
  by_contra! hn
  obtain ⟨x,r,hx,hr,hs,hj⟩:=arrive hl hh
  obtain ⟨y,hy,hg⟩:=outside hl (flat ..) ((jet _).symm ▸ warmed hl hs (hj r hr)) hn hs hx hr
  have hp:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) (raw p):=by fun_prop
  obtain ⟨t,ht,hk⟩:=draw hl (hs.drop hy.2.le) (hp.eventually
    ((cont_gap hl.axis.zero (hs _ ⟨hx.trans_lt hy.1,hy.2.le⟩)).eventually_const_lt hg))
  obtain ⟨q,⟨hq,z,hz,he⟩,hh⟩:=((hj y hy.1).and_eventually hk).exists
  obtain ⟨hb',hi,hs,hp⟩:=hh hq z ⟨hz.1,hz.2.le⟩ he
  exact hb _ hb' (green hb'.1.1 hb'.1.2.1 ((jet _).symm ▸ bad_pos hb') hs hz.1 hz.2 hi hp)

end Ore

end Chambers.Hinge
