import HingeGustTiny261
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

theorem shift_cont (t:ℝ):Continuous (fun p=>shift p t):=by unfold shift Gust.d Gust.T₀ T;fun_prop
theorem path (p:Vec):Continuous (shift p):=by unfold shift;fun_prop
@[simp] theorem here (p:Vec):shift p 0=p:=by simp [shift,Gust.d]
theorem power_reg:Continuous power:=by unfold power first T Gust.d;fun_prop
def Root (p:Vec) (x:ℝ):=x∈Ascend.hits (field (raw p)) 0
theorem clear (hl:p∈City) (hh:0<power p):∀ᶠw in 𝓝 (p,(0:ℝ)),¬Root w.1 w.2:=by
  obtain ⟨R,hR,hi⟩:=soft_tiny hl (flat ..) ((jet p).symm ▸ hh)
  have hp:0<Gust.d p:=(land.mp hl).warm
  have hq:Continuous Gust.d:=by unfold Gust.d;fun_prop
  filter_upwards [(continuous_fst.tendsto (p,(0:ℝ))).eventually
    (((raw_cont.tendsto p).eventually hi.eventually_nhds).and (hq.continuousAt.eventually_const_lt hp)),
    (continuous_snd.continuousAt (x:=(p,(0:ℝ)))).eventually_lt_const hR] with w hw hx hr
  obtain ⟨q,x⟩:=w
  have hc:Tendsto (coeff q) (𝓝[<] 0) (𝓝 (raw q)):=by
    have hm:Continuous (coeff q):=coeff_cont.comp (continuous_const.prodMk continuous_id)
    simpa only [Gust.start] using (hm.tendsto 0).mono_left nhdsWithin_le_nhds
  have he:HasRay (Gust.tilted q 0) 0 x:=by rw [Gust.tilted,Gust.start];exact hr.1
  have hd:=Gust.increasing hw.2 he
  have hf:gap (coeff q 0) 0 x=0:=by rw [Gust.start];exact hr.2
  have hs:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd hf
  have hg:∀ᶠg in 𝓝 (raw q),HasRay (field g) 0 x:=by
    have hj:ContinuousAt (fun g:Coeff=>((g,(0:Plane)),x)) (raw q):=by fun_prop
    exact hj.eventually (Ascend.Basin.Vale.passes (axis ..).1.1 hr.1).2
  obtain ⟨t,⟨hi,hr'⟩,he,ht⟩:=((hc.eventually (hw.1.and hg)).and
    ((hs.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠt in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin))).exists
  rw [sign_neg (sub_neg.mpr ht)] at he
  exact (sign_eq_neg_one_iff.mp he).not_ge (hi (pinned ..).1 (flat ..) x ⟨hr.1.pos,hx⟩ hr')
def Lows (p:Vec):Prop:=p∈City ∧ ∃x G,Low (raw p) x G
theorem limit {B:Set Vec} (hb:∀q∈B,Lows q) (hc:p∈closure B) (hl:p∈City) (hh:0<power p):
    ∃x G, Low (raw p) x G ∧ ∃ᶠw in 𝓝 (p,x),w.1∈B ∧ Root w.1 w.2:=by
  obtain ⟨a,ha,he⟩:=mem_closure_iff_seq_limit.mp hc
  have ht:=he.mono_left tail_le
  have hw(i):=hb _ (ha i)
  choose r g hr using fun i=>(hw i).2
  let w:Fleet (raw p):=⟨raw∘a,(raw_cont.tendsto p).comp ht,r,g,fun i=>(hw i).1,hr⟩
  rcases w.reaches hl with ⟨hy,_⟩|⟨x,G,hu,hk⟩
  · obtain ⟨i,hi⟩:=((ht.prodMk_nhds hy).eventually (clear hl hh)).exists
    exact (hi (hr i).hit).elim
  exact ⟨x,G,hk,(ht.prodMk_nhds hu).frequently (Eventually.frequently (.of_forall fun i=>⟨ha i,(hr i).hit⟩))⟩
theorem bad_low (hl:p∈City) (hh:p∈closure Bad):Lows p:=by
  have hy(q:Vec) (h:q∈Bad):Lows q:=⟨h.1.1,has_low h.1 ((jet _).symm ▸ bad_pos h)⟩
  obtain ⟨x,G,hx,_⟩:=limit hy hh hl (bad_limit hl hh)
  exact ⟨hl,x,G,hx⟩

end Ore

end Chambers.Hinge
