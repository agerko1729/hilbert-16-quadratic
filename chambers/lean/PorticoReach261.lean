import PorticoTrail261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Ridge
open Data (P H R model score)
variable {u v A B k l:ℝ}
lemma clip (hc:0≤P (box u v A B) t) (hu:0≤u) (hv:0≤v)
    (hl:0<left u v A B) (hr:0<right u v A B):1+t*u≠0 ∧ 1-t*v≠0:=by
  constructor
  · intro he
    have hh:u*P (box u v A B) t+left u v A B=0:=by
      unfold P left box Data.a Data.b Data.c
      linear_combination (1+2*B+A*v*(1-u*t))*he
    linarith only [hh,mul_nonneg hu hc,hl]
  intro he
  have hh:v*P (box u v A B) t+right u v A B=0:=by
    unfold P right box Data.a Data.b Data.c
    linear_combination (-1-2*B+A*u*(1+v*t))*he
  linarith only [hh,mul_nonneg hv hc,hr]
lemma hi_ne (hl:0<left u v A B) (hr:0<right u v A B) (hA:0<A) (hB:B=A*t) (hp:0<P (box u v A B) t):
    hi u v A B≠0:=by
  let w:=box u v A B
  let Y:=w.b*(w.b-1)-4*w.a*w.c
  let Z:=2*w.c*w.d-w.a*(1-w.b)
  have he:hi u v A B*Y-Z^2=4*A*left u v A B*right u v A B*P w t:=by
    unfold Y Z w hi left right P box Data.a Data.b Data.c Data.d;rw [hB];ring
  intro hh
  rw [hh] at he
  have hv:0<4*A*left u v A B*right u v A B*P w t:=by positivity
  linarith only [he,hv,sq_nonneg Z]
namespace Trail
variable {T:Trail} {s:ℝ}
def front (T:Trail) (t:ℝ):=1+T.middle t*T.U t
def hind (T:Trail) (t:ℝ):=1-T.middle t*T.V t
def deck (T:Trail) (t:ℝ):=hi (T.U t) (T.V t) (T.i t) (T.j t)
def Ready (T:Trail) (t:ℝ):=0<(T.here t).c ∧ 0<T.i t ∧ 0<T.front t ∧ 0<T.hind t ∧ 0<T.opening t ∧ 0<T.deck t
lemma Step.check (h:T.Step t s) (hi:T.i t≠0):ContinuousAt T.front t ∧ ContinuousAt T.hind t ∧ ContinuousAt T.deck t:=by
  have hv:ContinuousAt T.middle t:=(h.angle hi).continuousAt
  exact ⟨continuousAt_const.add (hv.mul h.ud.continuousAt),continuousAt_const.sub (hv.mul h.vd.continuousAt),
    (continuousAt_const.mul (h.da.continuousAt.pow 2)).add ((continuousAt_const.mul h.db.continuousAt).mul h.dd.continuousAt)⟩
lemma Step.near (h:T.Step t s) (hh:T.Ready t):∀ᶠz in 𝓝 t,T.Ready z:=by
  obtain ⟨hc,hi,ha,hb,hp,hq⟩:=hh
  obtain ⟨hl,hr,hw⟩:=h.check hi.ne'
  exact (h.dc.continuousAt.eventually_const_lt hc).and ((h.both.1.continuousAt.eventually_const_lt hi).and
    ((hl.eventually_const_lt ha).and ((hr.eventually_const_lt hb).and
      (((h.opens hi.ne').continuousAt.eventually_const_lt hp).and (hw.eventually_const_lt hq)))))
lemma limit {G:ℝ→ℝ} (hc:ContinuousAt G t) (hh:∃ᶠr in 𝓝[<] t,0<G r):0≤G t:=by
  by_contra! hn
  obtain ⟨r,hr,hr'⟩:= (hh.and_eventually ((hc.eventually_lt_const hn).filter_mono nhdsWithin_le_nhds)).exists
  exact hr.not_ge hr'.le
lemma touch {G:ℝ→ℝ} (hh:∃ᶠr in 𝓝[<] t,0<G r) (hd:0<deriv G t):G t≠0:=by
  intro he
  obtain ⟨_,hr,hr'⟩:=(hh.and_eventually (rising_sign hd he).2).exists
  exact hr.not_ge hr'.le
theorem Step.stay (h:T.Step t s) (hf:∃ᶠr in 𝓝[<] t,T.Ready r):T.Ready t:=by
  have hcf:=hf.mono fun _ g=>g.1
  have hc:=limit h.dc.continuousAt hcf
  have ha:0<T.i t:=by
    have hi:=add_pos h.left h.right
    rw [add_eq] at hi
    exact hc.trans_lt (sub_pos.mp (pos_of_mul_pos_right hi h.sum.le))
  have hc':0<(T.here t).c:=hc.lt_of_ne' (touch (G:=fun t=>(T.here t).c) (t:=t) hcf (by
    rw [h.dc.deriv]
    apply mul_pos h.pos
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) ha) (mul_nonneg (mul_nonneg h.up h.vp) hc)))
  obtain ⟨hl,hr,hq⟩:=h.check ha.ne'
  have hi:=hf.mono fun _ g=>g.2.2.2.2.1
  have hp:=limit (h.opens ha.ne').continuousAt hi
  obtain ⟨h₁,h₂⟩:=clip hp h.up h.vp h.left h.right
  have hl':= (limit hl (hf.mono fun _ g=>g.2.2.1)).lt_of_ne' h₁
  have hr':= (limit hr (hf.mono fun _ g=>g.2.2.2.1)).lt_of_ne' h₂
  have hm:=same ha.ne'
  have hp':0<T.opening t:=hp.lt_of_ne' (by
    intro he
    apply touch hi _ he
    rw [(h.opens ha.ne').deriv]
    exact mul_pos h.pos (rising h.up h.vp ha hc' hm hl' hr' h.left h.right he))
  exact ⟨hc',ha,hl',hr',hp',(limit hq (hf.mono fun _ g=>g.2.2.2.2.2)).lt_of_ne' (hi_ne h.left h.right ha hm hp')⟩
def Along (T:Trail) (x y:ℝ):=x≤y ∧ T.Ready x ∧ ∀t∈Icc x y,∃s,T.Step t s
lemma Along.ready (h:T.Along x y):∀t∈Icc x y,T.Ready t:=by
  let S:=interior {t|T.Ready t}
  obtain ⟨r,hr⟩:=h.2.2 x ⟨le_rfl,h.1⟩
  have hx:x∈S:=mem_interior_iff_mem_nhds.mpr (hr.near h.2.1)
  have hS:S⊆{t|T.Ready t}:=interior_subset
  have hh:=Data.suggest (A:=id) (B:=fun t=>t∈S) (y:=y) hx continuous_id.continuousOn (fun _ ha=>isOpen_interior.mem_nhds ha) (by
    intro t ht hf
    obtain ⟨s,hs⟩:=h.2.2 t ⟨ht.1.le,ht.2⟩
    exact mem_interior_iff_mem_nhds.mpr (hs.near (hs.stay (hf.mono fun _ hw=>hS hw))))
  exact fun t ht=>hS (hh t ht)
lemma Along.region (h:T.Along x y) (ht:t∈Icc x y):Data.Open (T.here t):=by
  obtain ⟨s,hs⟩:=h.2.2 t ht
  obtain ⟨_,hi,_,_,hp,hq⟩:=h.ready t ht
  exact testing hq hs.left hs.right hi (same hi.ne') hp
lemma Along.flow (h:T.Along x y):ContinuousOn T.here (Icc x y):=by
  intro t ht;obtain ⟨s,hs⟩:=h.2.2 t ht;exact hs.ode.continuousAt.continuousWithinAt
lemma Along.grows (h:T.Along x y):StrictMonoOn (score ∘ T.here) (Icc x y):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (Data.ratio.comp_continuousOn h.flow)
  intro t ht
  obtain ⟨s,hs⟩:=h.2.2 t (interior_subset ht)
  obtain ⟨hc,hi,_⟩:=h.ready t (interior_subset ht)
  have he:HasDerivAt (score ∘ T.here) (s*score (T.next t)) t:=(hs.da.fun_add hs.dc).congr_deriv (mul_add ..).symm
  rw [he.deriv];exact mul_pos hs.pos (score_pos hs.up hs.vp hi hc.le)
end Trail
end Ridge
end Chambers.Portico
