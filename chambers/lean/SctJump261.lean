import SctStrongLimit261
import AscendShelf261
import AscendSinkStack261

/-! Use affine coordinates through an ordinary or flat
    contact. The lower and main leading coefficients
    remain free. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct
variable {f : Coeff} {m : Plane}
theorem onlyAt.simple (h : onlyAt f m) : SimpleZeros f:=by
  intro p hp
  by_cases e:p=m
  · exact e.symm ▸ h.2.1.ne'
  exact (h.2.2 p hp e).ne
theorem loneSink.regular (h : loneSink f m) : ¬badFinite f:=by
  rintro ⟨p,hp,he|⟨hd,he⟩⟩
  · exact h.1.simple p hp he
  by_cases e:p=m
  · exact h.2.ne (e ▸ he)
  exact (h.1.2.2 p hp e).not_gt hd
theorem loneSink.near (h : loneSink f m) (hi : ¬badInfinity f) :
    ∀ᶠ v in 𝓝 (f,m),vel v.1 v.2=0 → loneSink v.1 v.2:=by
  have hl:=leading_of_good_infinity hi
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.1.simple
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ m → det g (b p g)<0 := by
    apply (Zeros.finite hl h.1.simple).eventually_all.mpr
    intro p hp
    by_cases he : p=m
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    exact (hc.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const
      (h.1.2.2 p hp he))).mono fun _ h _ => h
  filter_upwards [continuousAt_fst.eventually hh,continuousAt_fst.eventually hbij,(hb m h.1.1).unique,
    Zeros.det_continuous.continuousAt.eventually_const_lt h.1.2.1,
    Zeros.tr_continuous.continuousAt.eventually_lt_const h.2] with v hh hbij he hd ht hv
  refine ⟨⟨hv,hd,?_⟩,ht⟩
  intro n hz hn
  obtain ⟨q,hq,rfl⟩:=hbij.2.2 hz
  exact hh q hq (by rintro rfl;exact hn (he hv))
end Chambers.Sct

namespace Chambers.Sct.Jump
open FourCycles (Params)
open Bautin (model)
abbrev Site:=Plane × Ascend.Base
def recode (p : Params) : Site:=((p.q,p.C),p.A,p.e,p.j)
def decode (v : Site) : Params:=⟨v.1.1,v.1.2,v.2.1,v.2.2.1,v.2.2.2⟩
@[simp] theorem getP (p : Params) : decode (recode p)=p:=rfl
@[simp] theorem getV (v : Site) : recode (decode v)=v:=rfl
def F (v : Site) := model (decode v)
def Close (f : Coeff) (v : Site) := ∃ᶠ w in 𝓝 v,JoinedIn U f (F w)
def raised (v : Site) := Ascend.Shelf.code (decode v)
@[simp] theorem lower (v : Site) : Ascend.Shelf.form (raised v)=decode v:=Ascend.Shelf.recover _
variable {v : Site} {m : Plane}
theorem rise (hq : 0<v.1.1) : AnalyticAt ℝ raised v:=by
  apply ContDiffAt.analyticAt
  unfold raised Ascend.Shelf.code Ascend.height Ascend.base Ascend.ceiling Params.t decode
  fun_prop (disch:=positivity)
theorem smooth (hq : 0<v.1.1) : AnalyticAt ℝ (fun w => FourCycles.Flow.coefficients (decode w).field) v := by
  simpa only [comp_def,lower] using (Ascend.Shelf.smooth (v:=raised v) hq).comp (rise hq)
theorem works (hq : 0<v.1.1) : ContinuousAt F v:=by
  unfold F
  simpa only [comp_def,lower] using (Ascend.Shelf.works (v:=raised v) hq).comp (rise hq).continuousAt
theorem branch (hq : 0<v.1.1) (hy : 0<m.2) (hs : onlyAt (F v) m) :
    ∃ a : Site → Plane, a v=m ∧ AnalyticAt ℝ a v ∧ ∀ᶠ w in 𝓝 v, vel (F w) (a w)=0 :=by
  obtain ⟨b,he,hb,hh,_⟩:=Ascend.Shelf.branch (v:=raised v) hq hy
    (by rw [lower,Ascend.evalu];exact hs.1) (by rw [lower,Ascend.determinant];exact hs.2.1)
  refine ⟨b ∘ raised,he,hb.comp (rise hq),?_⟩
  simpa only [lower,Ascend.evalu,comp_apply,F] using ((rise hq).continuousAt.eventually hh)
theorem infinite_good (h : (decode v).indefinite) : ¬badInfinity (F v):=by
  apply (show Chart.Form (F v) from ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,.inl ⟨h.2.2.1,h.2.2.2,h.2.1⟩⟩).infty.1

structure Frame (v : Site) (a : Site → Plane) : Prop where
  range : (decode v).indefinite
  sink : loneSink (F v) (a v)
  safe : ¬circuit (F v)
  pos : 0<(a v).2
  smooth : AnalyticAt ℝ a v
  solve : ∀ᶠ w in 𝓝 v,vel (F w) (a w)=0
namespace Frame
variable {a : Site→Plane} (h : Frame v a)
include h
theorem q : 0<v.1.1:=h.range.2.2.1
theorem stable : ∀ᶠ w in 𝓝 v,Frame w a := by
  have ht:=works h.q
  have hc:=h.smooth.continuousAt
  have hb:=infinite_good h.range
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds h.q h.range.2.2.2),
    continuousAt_fst.snd.eventually_const_lt h.range.2.1,continuousAt_snd.fst.eventually_const_lt h.range.1,
    (ht.prodMk hc).eventually (h.sink.near hb),ht.eventually (Limit.no_circuit_near h.sink.regular hb h.safe),
    hc.snd.eventually_const_lt h.pos,h.smooth.eventually_analyticAt,eventually_eventually_nhds.mpr h.solve]
    with w hq hC hA hs hi hy ha he
  exact ⟨⟨hA,hC,hq⟩,hs he.self_of_nhds,hi,hy,ha,he⟩
theorem zero : (decode v).field.eval (a v)=0 := (Ascend.evalu ..).trans h.sink.1.1
theorem tr_neg : (decode v).field.trace (a v)<0 := (Ascend.trace ..).trans_lt h.sink.2
end Frame
end Chambers.Sct.Jump
