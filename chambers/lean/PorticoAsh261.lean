import PorticoLight261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u:Data}
open FourCycles.Focus.General (mode D4 F4 order)
def back (u:Data):Data:=((-a u,b u),(-c u,d u))
lemma turn:model (back u)= -reflect (model u):=by funext i;fin_cases i <;>simp [model,back,reflect,a,b,c,d]
lemma dull (hu:Open u) (ha:a u≤0) (hc:c u≤0) (hs:score u<0):Blank (model u):=by
  have hl:Open (back u):=by rw [Open,turn];exact turn_low hu
  have hh:score (back u)= -score u:=by unfold score;change -a u+ -c u= _;ring
  have ht:Colour (back u):=⟨hl,neg_nonneg.mpr ha,neg_nonneg.mpr hc,hh.symm ▸ neg_pos.mpr hs⟩
  have hj:=ht.blank
  rw [turn] at hj
  constructor
  · rintro ⟨G,hG⟩
    have he:¬∃G,(field ((-1:ℝ) • reflect (model u))).PeriodicOrbit G:=by rw [neg_one_smul];exact hj.1
    exact he ⟨_,(clockChange _ _ (by norm_num)).periodic ((mirror_push _).conjugacy.periodic hG)⟩
  intro he
  have hv:=reverse_circuit ((reflect_frame (model u)).carry_circuit he)
  rw [neg_one_smul] at hv
  exact hj.2 hv
lemma yard (h:Open u):Hinge.Pier.Yard (model u) 0:=⟨home h,good,sense rot⟩
def Ember (f:Coeff) (u:Data):=Open u ∧ score u<0 ∧ Border f (model u) ∧ ¬circuit (model u)
lemma live (h:Open u) (hs:score u<0) (ho:Solo f) (hb:Border f (model u)):¬Blank (model u):=by
  intro ht
  have hr:=home h
  have hi:Hopf.Clean (model u) 0:=⟨zero,hr.det,trace,hr.simple,hr.inf,ht.2,fun _ _ h' =>ht.1 ⟨_,h'.projects⟩,
    fun _ he hd _ => hr.unique he hd.le⟩
  have hn:=hi.near (Hopf.cubic zero trace hr.det (first.trans_ne hs.ne))
  have hh:Continuous (fun k:Coeff=>(k,(0:Plane))) := by fun_prop
  obtain ⟨g,hg,hh⟩:=((hb.alone (yard h) ho).and_eventually ((hh.tendsto _).eventually hn)).exists
  have he: (field g).cycles=∅:=((hh hg.room.zero).1 (mul_pos_of_neg_of_neg hg.red (first.trans_lt hs))).2
  have :=hg.one
  simp only [he,encard_empty,zero_ne_one] at this
lemma colours (h:Open u) (hs:score u<0) (hh:¬Blank (model u)):(0<a u ∧ c u<0) ∨ (a u<0 ∧ 0<c u):=by
  rcases lt_or_ge 0 (a u) with ha|ha
  · exact .inl ⟨ha,by unfold score at hs;linarith only [hs,ha]⟩
  have hc:0<c u:=lt_of_not_ge fun hc=>hh (dull h ha hc hs)
  exact .inr ⟨by unfold score at hs;linarith only [hs,hc],hc⟩
lemma hearth (h:Open u) (ha:a u≠0) (ht:Taut (model u) 0):Hearth (model u) 0:=
  ⟨home h,trace,rot.rot,⟨(0,1),trace.trans_ne one_ne_zero⟩,fun _ =>no_flat ha,ht⟩
lemma neg_meter (hs:score u<0) (hn:v≠0):Hinge.Pier.meter (model u) 0 v<0:=by
  have h:=meter_scale 1 u v
  simp only [one_smul,one_pow,one_mul] at h
  rw [h];exact mul_neg_of_pos_of_neg (sq_pos hn) hs
lemma minus (h:Open u) (hs:score u<0):Noncenter (model u):=by
  intro r hr
  have hn:D4 (mode (field (model u)) 0)<0:=neg_of_mul_neg_right (first.trans_lt hs) (by norm_num)
  have hm:=Hopf.zeroTrace trace (home h).det
  let P:=order hm (F4 _) hn.ne
  have hv:P.c<0:=mul_neg_of_pos_of_neg (div_pos hm.wpos (pow_pos hm.wpos _)) hn
  obtain ⟨x,hx,hh⟩:=Hopf.stable_test P hm (mul_pos_of_neg_of_neg hv neg_one_lt_zero) hr
  have hi:=hh.self_of_nhds zero
  rw [mul_neg_one,neg_pos] at hi
  exact ⟨x,hx,hi.ne⟩
lemma Ember.open' (h:Ember f u) (ho:Solo f):∀ᶠz in 𝓝 u,Ember f z:=by
  obtain ⟨hl,hs,hb,hc⟩:=h
  have hh:=live hl hs ho hb
  have ha:a u≠0:=(colours hl hs hh).elim (fun h=>h.1.ne') (fun h=>h.1.ne)
  have hk:=hearth hl ha (taut hl hs.ne hh)
  have hn:¬Branded (model u) 0:=by
    intro ht
    obtain ⟨v,hv,he⟩:=(ht.check fun _ hv=>(neg_meter hs hv).le).1
    exact (neg_meter hs hv).ne he
  have he:=hb.roomy ho hk (minus hl hs) hc hn
  filter_upwards [hl.near,ratio.continuousAt.eventually_lt_const hs,
    (continuous.tendsto u).eventually (Limit.simple_no_circuit hk.room.simple hk.room.inf hc),
    (continuous.tendsto u).eventually he.near] with z hz hs hc he
  exact ⟨hz,hs,he.bordering (yard hz) trace hc,hc⟩
end Data
end Chambers.Portico
