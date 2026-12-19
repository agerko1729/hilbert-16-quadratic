import SurgeSluice261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
variable {a:Coeff→Plane}
theorem rise (z:Camp f q C r m) (hb:Zeros.Branch (F q C r) m a) (ha:AnalyticAt ℝ a (F q C r))
    (hy:K r<m.2) (hx:x∈hits (field (F q C r)) m) (hn:deriv (Confinement.delta (field (F q C r)) m) x=0):
    0<deriv (fun t=>land 1 (entry q C (contact q C r) a ((r,x),t))) 0:=by
  let d:=contact q C r
  have he:(field (F q C r)).eval m=0:=(field_eval ..).trans z.zero
  have hu:=curve (q:=q) (C:=C) (r:=r) d
  have hv:=ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)
  have hw:HasDerivAt (fun t=>entry q C d a ((r,x),t)) ((dir q C r d,fderiv ℝ a (F q C r) (dir q C r d)),0) 0:=
    (hu.prodMk hv).prodMk (hasDerivAt_const 0 x)
  have hj:=(passes he hx.1).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (harbor hb).symm
  simp only [land,one_mul]
  exact (raises z hy hx hn _).trans_eq hj.deriv.symm
theorem counts (h:afloat q C (r,m)) (hd:Divided ((F q C r,m),x)):
    Corners.Loaded 2 (F q C r) m:=by
  obtain ⟨l,u,hl,hr⟩:=hd
  obtain ⟨hh,hy,hg⟩:=h
  have he:= (field_eval ..).symm.trans hg.1
  have hn: (field (F q C r)).trace m<0:=(field_trace ..).trans_lt (negative hh he hy)
  exact double_pair hh ((zero_lt_one.trans hh.hp.1).trans hy) hn.ne hg hl hr le_rfl
theorem go (z:Camp f q C r m) (hy:K r<m.2) (hg:m∈(field (F q C r)).good)
    (hx:x∈hits (field (F q C r)) m) (hn:deriv (Confinement.delta (field (F q C r)) m) x=0):
    ∃T>0,∀ᶠv in 𝓝 ((r,m),x),Carries f q C v.1.1 v.1.2 → v.2∈hits (field (F q C v.1.1)) v.1.2 →
       ∀t∈Ioc 0 T,road v.1.1 (contact q C r) t∈trail f q C:=by
  let d:=contact q C r
  obtain ⟨a,hb,ha⟩:=Curve.branches z.zero z.room.det.ne'
  obtain ⟨T,hT,h⟩:=Push.openPair (k:=entry q C d a) (u:=(r,x)) (L:=1) (harbor hb) (steady ha)
    hg.1 hx hn (by rw [one_mul];exact falls z hy hx hn) (rise z hb ha hy hx hn) (water (d:=d) z hb hy hg)
  refine ⟨T,hT,?_⟩
  have h₁:ContinuousAt (fun v:(Slice×Plane)×ℝ=>(v.1.1,v.2)) ((r,m),x):=by fun_prop
  have h₂:ContinuousAt (fun v:(Slice×Plane)×ℝ=>(F q C v.1.1,v.1.2)) ((r,m),x):=
    ((cont q C r).continuousAt.comp_of_eq continuousAt_fst.fst rfl).prodMk continuousAt_fst.snd
  filter_upwards [h₁.eventually h,h₂.eventually hb.unique] with v hv ha hcar hh t ht
  have he:a (F q C v.1.1)=v.1.2:=ha hcar.loaded.zero
  have h₀:passage (entry q C d a ((v.1.1,v.2),0))=0:=by simpa [entry,sail,recorded,passage,he] using hh.2
  apply Sweep.advance (g:=road v.1.1 d) hcar (from_zero ..) ht.1 (by unfold road;fun_prop)
  intro s hs
  obtain ⟨hc,hd⟩:=hv h₀ s ⟨hs.1,hs.2.trans ht.2⟩
  exact ⟨_,hc.1,counts hc hd,hc.2.1⟩
end Fold
end Chambers.Rock.Surge