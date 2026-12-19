import SkiesLarchExpel261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press.Larch
open Skies.Median.Haven.Larch (Bank)
open FourCycles (Params)
open FourCycles.Variation (lam b₀ κ)
open Ascend (Base)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p : Params} (u : Flight p) {y : ℝ}


open Ascend.Basin (Area)
theorem stem (h : Bank p) : (V p).1<0 := by
  have ha := h.pos
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact neg_neg_of_pos (h.broad)
theorem edit_rate (h : Bank p) (d : Base) (hy : 0<y) :
    let m:=u.tangent y
    let n:=u.ratioTerm y
    let a:=stroke p d
    RV p d m y+(a*shape p m y)*(Rm p m y-n*y^2)-n*QV p d y-(a*rock p m n y)*Flight.run p m y =
      a*levy p m y+(d.2.1-a*(V p).2.1)*y+(d.2.2-a*(V p).2.2) := by
  have he : d.1=stroke p d*(V p).1 := (div_mul_cancel₀ _ (stem h).ne).symm
  dsimp only
  have hh := (u.run_pos hy).ne'
  unfold rock tilt
  rw [mul_assoc (stroke p d) _ (Flight.run ..),sub_mul,div_mul_cancel₀ _ hh,div_mul_cancel₀ _ hh]
  unfold RV QV;rw [he];ring


open Ascend.Dune.Course (Track Lift pace)
open Pull (edited)
def Falls (p:Params) (d:Base):=d.2.1<stroke p d*(V p).2.1∧d.2.2<stroke p d*(V p).2.2
theorem falling (h:Bank p) {d:Base} (he:Falls p d):
    ∃ l:Lift u,∃r>0,∀y,0<y→ r*(1+y)≤(-1)*l.act d y:=by
  let a:=stroke p d
  let f:=fun y=>a*shape p (u.tangent y) y
  let k:=fun y=>a*rock p (u.tangent y) (u.ratioTerm y) y
  obtain ⟨B,hB⟩:=rim_bound u
  let E:= |a| *B
  have hf:∀y,0<y→|(1+y)*f y|≤E:=multiplies a (fun y hy=>(hB y hy).1)
  have hk:∀y,0<y→|(1+y)*k y|≤E:=multiplies a (fun y hy=>(hB y hy).2)
  have hD:∀y,0<y→HasDerivAt f (k y/y) y:=by
    intro y hy;apply ((rim_D u h.range hy).const_mul a).congr_deriv
    unfold k;ring
  let l:Lift u:=⟨f,k,hD,E,fun y hy=>⟨hf y hy,hk y hy⟩⟩
  let b:=a*(V p).2.1-d.2.1
  let c:=a*(V p).2.2-d.2.2
  refine ⟨l,min b c,lt_min (sub_pos.mpr he.1) (sub_pos.mpr he.2),fun y hy=>?_⟩
  have hu:l.act d y= -(b*y+c):=by
    have hi:=edit_rate u h d hy
    simp only [levy,κ,h.toRest.flat,neg_zero,zero_div,zero_mul,mul_zero,zero_add] at hi
    change RV p d _ _+f y*(Rm _ _ _-_)-_-k y*_=_
    unfold f k b c a
    linarith only [hi]
  rw [hu]
  linarith only [min_le_right b c,mul_le_mul_of_nonneg_right (min_le_left b c) hy.le]
open Ascend
theorem avoid {g:ℝ→Params} {a t:ℝ} {d:Base} (h:Track g d a t) (hp:Bank (g t)) (hd:Falls (g t) d)
    (hv:∀ᶠx in 𝓝[<] t,Bank (g x) ∧ Basin.side (g x) false ∧ Descends (g x) (vertex (g x))):
    ¬Nonempty (Flight (g t)):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hr,he⟩:=falling u hp hd
  let J:=fun x=>Flight.run (g x) (l.left (pace g d t x) (g x).A) (g x).A
  have hA:=h.A.continuousAt
  have hP:=hp.pos
  have hQ:=hp.left
  have hk:ContinuousAt J t:=by
    have hm:ContinuousAt (fun x=>l.left (pace g d t x) (g x).A) t:=
      ((u.tangent_rate hP).continuousAt.comp (f:=fun x=>(g x).A) hA).add
      (h.paceD.continuousAt.mul ((l.slope _ hP).continuousAt.comp (f:=fun x=>(g x).A) hA))
    have hq:ContinuousAt (fun x=>(g x).q) t:=h.code.fst.fst
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have h₀:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hp.pos

  obtain ⟨x,⟨hh,ho,hn⟩,hx,hk⟩:=(hv.and ((l.trend h (.inr rfl) hr he).and
    ((hk.eventually_mem (Ioi_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w,hw⟩:=l.lee hh.toRest.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  let b:=hh.bay ho
  apply Dune.no_lee b (hh.finite ho) hn w
  apply pos_of_mul_pos_left _ hh.pos.le
  change 0<(w.path (vertex (g x)).2-(vertex (g x)).1)*(vertex (g x)).2
  rw [←w.span_eq _ hh.pos,w.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero,hw]
  exact hk
end Chambers.Bautin.Sky.Press.Larch