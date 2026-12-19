import SkiesEchoOuter261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Wheel Trine
variable {w z:Data} {s:ℝ}
def Port (s:ℝ) (w:Data):=∃z,Outer s z ∧ Lane s w z
def Found (P:Data→Prop) (w:Data):=∃z,z.f∈U ∧ P z ∧ JoinedIn U w.f z.f
def East:=Found Jet.Linked
def West:=Found Wave.Echo.Summit
theorem Found.prepend {P:Data→Prop} (hz:Found P z) (hj:JoinedIn U w.f z.f):Found P w:=by
  obtain ⟨x,hx,hp,hk⟩:=hz;exact ⟨x,hx,hp,hj.trans hk⟩
theorem East.joins (hw:East w) (hz:East z):JoinedIn U w.f z.f:=by
  obtain ⟨x,hx,⟨v,hv,he,hj⟩,hf⟩:=hw
  obtain ⟨y,hy,⟨u,hu,hg,hk⟩,hr⟩:=hz
  have hl:Lane 1 v u:=Deck.joined (e:=false) hv hu he hg
  exact (hf.trans (Lane.joins ((hj.trans hl).trans hk.symm) hx hy)).trans hr.symm
theorem West.joins (hw:West w) (hz:West z):JoinedIn U w.f z.f:=by
  obtain ⟨x,hx,hv,hf⟩:=hw
  obtain ⟨y,hy,hu,hr⟩:=hz
  exact (hf.trans (Lane.joins (hv.joins hu) hx hy)).trans hr.symm
theorem dock (h:Backing 1 s w) (he:Plain w) (hg:Through w) (ht:¬neutral (atRate w 0).f):
    Lane s w (atRate w 0) ∧ ((s*ell w<0∧Hopf.Clean (atRate w 0).f (atRate w 0).q) ∨ Outer s (atRate w 0)):=by
  have hv:=avoids (as_branch h) (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  rw [route_nil] at hv
  have hr:=at_roots h.1.h 0
  have hh:=at_weak h.1.h
  have hs:=left_ne_zero_of_mul h.2.2.ne'
  have ha:Lifted s (atRate w 0):=raised hr (weak_turn hr hh) hs (by rw [hh,mul_zero]) (fun _=>he.1) ht hv
  refine ⟨weak_join h hg ha,?_⟩
  have hk:=often_few h hg
  rcases lt_or_gt_of_ne (mul_ne_zero hs he.1) with hl|hl
  · exact .inl ⟨hl,hk.clean hr hh h.2.1 hl⟩
  exact .inr (hk.outer hr hh h.2.1 hl he.2 ht)
theorem Outer.left (h:Outer 1 w):w.m<0:=by
  rcases h.shear.lt_or_gt with he|he
  · exact he
  have hv:=positive_clean h.h h.zero h.south (by simpa using h.sign) he
  obtain ⟨G,hG⟩:=encard_ne_zero.mp (h.few.2.trans_ne one_ne_zero)
  obtain ⟨v,T,hv',_⟩:=Lift.of_periodic hG.1.1
  exact (hv.no_orbit _ _ hv').elim
theorem sink_docked (h:Backing 1 (-1) w):West w ∨ Found (Port (-1)) w:=by
  obtain ⟨z,hz,hp,hm,hj⟩:=normal h one_pos
  obtain ⟨x,hx,he,ha,_,hk,hl⟩:=aligned hz hp (sink_route hz hm)
  obtain ⟨hv,h₁|h₁⟩:=dock hx he (ha.sinks hx) hk
  · have hh:0<ell (atRate x 0):=by change 0<ell x;linarith only [h₁.1]
    exact .inl ⟨_,hx.1.reg,(Wave.Echo.clear_summit (at_roots hx.1.h 0) hx.2.1.le hh h₁.2).prepend hv,hj.trans hl⟩
  exact .inr ⟨_,hx.1.reg,⟨_,h₁,hv⟩,hj.trans hl⟩
theorem source_docked (h:Backing 1 1 w) (he:Plain w) (hm:0≤eve w):East w:=by
  obtain ⟨x,hx,hp,ha,hv,hk,hj⟩:=aligned h he (source_route h hm)
  have hr:=pos_of_mul_pos_right hv hm
  obtain ⟨hv,h₁|h₁⟩:=dock hx hp (source_route hx hr.le) hk
  · have hh:ell (atRate x 0)<0:=by change ell x<0;linarith only [h₁.1]
    exact ⟨_,hx.1.reg,(Wave.clear_linked (at_roots hx.1.h 0) hx.2.1.le hh h₁.2).prepend hv,hj⟩
  exact (h₁.left.not_ge hr.le).elim
end Chambers.Skies.Median.Coast