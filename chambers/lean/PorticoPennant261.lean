import PorticoKay261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z:Data} {s r:ℝ}
def Bolt (u z:Data) (s t:ℝ):= (∀p,0≤cost u z s p) ∧ Axis u z s ∧
  (∀p,p.1=t*p.2→cost u z s p=0)
lemma one_bolt:Bolt u (one t) 0 t:=by
  exact ⟨by intro;rw [first_cost];positivity,axis_one (fun _=>first_cost), by intro p hp;rw [first_cost,hp];ring⟩
lemma Bolt.escape (he:Bolt u z s t) (hl:Open u) (ht:Taut (model u) 0) (ha:a u≠0)
    (h:Keyed u t) (hd:Draft (model u) (delta z)):¬circuit (model u):=by
  intro hh
  obtain ⟨K,hg,hk,p,hp,hv⟩:=loop_guard (home hl) rot hh
  refine hd.knot (Z:=pose (torsion u z s) s) hg (home hl) ?_ hp hv
  apply current hg he.1 he.2.1
  intro q hq hz
  have hi:Hinge.Aligned (model u) q:=by
    intro v hn h
    have hH:=ht v hn h
    rw [pivot] at hH
    exact Rotor.plane hn h hg hk (right_ne_zero_of_mul (Rotor.side hn h hl).ne) hH hq.1
  refine ⟨he.2.2 q (h _ hz (hg.nonzero hq.1) hi),?_⟩
  exact fun h=>hg.nonzero hq.1 (no_flat ha hz (trace.trans h))
def Pennant (f:Coeff) (p:Data×ℝ):=Ember f p.1 ∧ (H p.1 p.2=0→Keyed p.1 p.2)
lemma Pennant.near (h:Pennant f (u,t)) (ho:Solo f):∀ᶠv in 𝓝 (u,t),Pennant f v:=by
  have he:=h.1
  have hk:∀ᶠv:Data×ℝ in 𝓝 (u,t),H v.1 v.2=0→Keyed v.1 v.2:=by
    by_cases hH:H u t=0
    · exact (h.2 hH).near he.1 (taut he.1 he.2.1.ne (live he.1 he.2.1 ho he.2.2.1)) hH
    have hc:Continuous (fun v:Data×ℝ=>H v.1 v.2):=by unfold H P R a b c d;fun_prop
    exact (hc.continuousAt.eventually_ne hH).mono (fun _ h hh=>(h hh).elim)
  exact ((continuous_fst.tendsto _).eventually (he.open' ho)).and hk
def Quench (f:Coeff) (u:Data):=Open u ∧ a u≠0 ∧ score u=0 ∧ ∃ᶠz in 𝓝 u,Ember f z
def Crest (f:Coeff) (u:Data):=Open u ∧ a u≠0 ∧ score u=0 ∧ signal u 0≠0 ∧ Border f (model u) ∧ ¬circuit (model u)
lemma approach {G:ℝ→Data} (hd:HasDerivAt G z t) (ho:Solo f) (hb:∃ᶠr in 𝓝[<] t,Ember f (G r)):
    Border f (model (G t)) ∧ Draft (model (G t)) (delta z):=by
  have he:=Ridge.express hd
  exact ⟨Border.closed (he.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hb.mono (fun _ h=>h.2.2.1)),
    draft rfl he (hb.mono fun _ h=>h.2.2.1.alone (yard h.1) ho)⟩
variable {G:ℝ→Data×ℝ}
def Fly (G:ℝ→Data×ℝ) (t:ℝ):=ContinuousAt G t ∧ Open (G t).1 ∧ a (G t).1≠0 ∧ H (G t).1 (G t).2=0 ∧
  ∃z s,HasDerivAt (fun t=>(G t).1) z t ∧ Bolt (G t).1 z s (G t).2
lemma Fly.arrive (h:Fly G t) (ho:Solo f) (hb:∃ᶠr in 𝓝[<] t,Pennant f (G r) ∧ H (G r).1 (G r).2=0):
    Border f (model (G t).1) ∧ Keyed (G t).1 (G t).2 ∧ (Taut (model (G t).1) 0 → ¬circuit (model (G t).1)):=by
  obtain ⟨hc,hl,ha,ht,z,s,hd,he⟩:=h
  obtain ⟨hi,hj⟩:=approach hd ho (hb.mono fun _ h=>h.1.1)
  have hk:=keyed_limit hl ((hc.tendsto.mono_left nhdsWithin_le_nhds).frequently (hb.mono fun _ h=>h.1.2 h.2))
  exact ⟨hi,hk,fun hh=>he.escape hl hh ha hk hj⟩
lemma Pennant.fly (h:Pennant f (G x)) (ho:Solo f) (hxy:x<y) (hh:∀t∈Icc x y,Fly G t)
    (hs:∀t∈Ico x y,score (G t).1<0) (hy:score (G y).1=0):
    Quench f (G y).1 ∧ (signal (G y).1 0≠0→Crest f (G y).1):=by
  have hm (s) (he:s∈Ico x y):Pennant f (G s):=by
    refine suggest h (fun t ht=>(hh t ⟨ht.1,ht.2.trans he.2.le⟩).1.continuousWithinAt)
      (fun _ h=>h.near ho) ?_ s ⟨he.1,le_rfl⟩
    intro t ht hg
    have hv:=hh t ⟨ht.1.le,ht.2.trans he.2.le⟩
    have hp:=hs t ⟨ht.1.le,ht.2.trans_lt he.2⟩
    obtain ⟨hb,hk,hc⟩:=hv.arrive ho (hg.and_eventually ((show ∀ᶠr in 𝓝[<] t,r∈Ioo x t from Ioo_mem_nhdsLT ht.1).mono
      (fun r hr=>(hh r ⟨hr.1.le,hr.2.le.trans (ht.2.trans he.2.le)⟩).2.2.2.1)))
    exact ⟨⟨hv.2.1,hp,hb,hc (taut hv.2.1 hp.ne (live hv.2.1 hp ho hb))⟩,fun _=>hk⟩
  have he:∃ᶠr in 𝓝[<] y,Pennant f (G r) ∧ H (G r).1 (G r).2=0:=by
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT hxy] with r hr
    exact ⟨hm _ ⟨hr.1.le,hr.2⟩,(hh _ ⟨hr.1.le,hr.2.le⟩).2.2.2.1⟩
  have hv:=hh y ⟨hxy.le,le_rfl⟩
  obtain ⟨hb,hk,hc⟩:=hv.arrive ho he
  exact ⟨⟨hv.2.1,hv.2.2.1,hy,(hv.1.fst.tendsto.mono_left nhdsWithin_le_nhds).frequently (he.mono fun _ h=>h.1.1)⟩,
    fun ht=>⟨hv.2.1,hv.2.2.1,hy,ht,hb,hc (tight hy hv.2.2.1 ht)⟩⟩
end Data
end Chambers.Portico
