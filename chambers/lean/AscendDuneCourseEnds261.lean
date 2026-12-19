import AscendDuneCourseProper261
import AscendDuneCourseExits261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}

open Channel (Drag Hitch Lane)
local notation "turn" => Channel.turn
local notation "duration" => Channel.duration
open MotionEnds (Before)
local notation "I" => Ioo (0:ℝ) 1
def Contact (f:Coeff):=(∃c,Drag f c ∧ c.α=0) ∨ ∃c m x,Hitch f c m x
theorem Drag_back (hu:Visit f (model p)) (h:Drag (model p) c):Drag f c:=by
  refine ⟨h.toGood,h.angle,?_,h.safe,h.lower⟩
  exact h.touch.mono fun _ hv=>⟨hv.1,hu.trans hv.2⟩
theorem close (h:Stays 1 false f p) (hp:p.θ<0)
    (he:∀t∈Icc 0 (duration p),Stream.Entry (turn p t)):Contact f:=by
  obtain ⟨⟨m,z,w⟩,hv⟩:=h
  rcases Channel.line w hp he with hh|⟨t,_,r,x,hh⟩
  · exact .inl ⟨_,Drag_back hv hh,Channel.arrives w.toSun⟩
  exact .inr ⟨_,_,_,Drag_back hv hh.toDrag,hh.hot,hh.edge,hh.flat⟩
theorem direct (h:Stays 1 false f p) (hp:p.θ<0) (he:0≤lo p):Contact f:=
  close h hp fun _ ht=>(Channel.driven (Channel.base h.1.choose_spec.choose_spec hp) ht).front he
theorem Path.terminal (h:Path p g) (hp:Sun p) (hl:p.θ<0) (ht:t∈I) (hv:lo (g t)≤0)
    (hh:Before 1 false f g s t) (hs:s<t):Contact f ∨ Stays 1 false f (g t):=by
  have hw:=h.tracks _ ht
  have hu:=h.proper hp hl ht hh hs hv
  have hm:=hh.touch hs hw.code
  have hf:∀x,(g x).θ<0:=fun x=>(h.angle _).trans_lt hl
  rcases (height_nn hu.toSun hm).eq_or_lt with he|he
  · obtain ⟨t,ht,hk⟩:=((hh.near hs).and ((hw.viable hu he.symm).filter_mono nhdsWithin_le_nhds)).exists
    exact .inl (close ht (hf _) (fun _ hs=>viable ht.1.sun hk hs))
  by_cases hr:Rig 1 false (g t)
  · have h₁:Rig 1 false (param (codeP (g t))):=by simpa
    right;simpa using Stays.limit h₁ hm
  have hk:=rate_neg hu.toSun he
  have hd:Drag f (g t):=⟨hu,hf _,hm,hw.no_circuit hu (hf _) hk hh hs,hw.passive hu (hf _) hk hh hs⟩
  exact .inl (.inr ⟨_,hd.hitch he hr⟩)

def goal (p:Params):=p.k/(1+p.q)
theorem reaches (h:Rig 1 false p) (hl:p.θ<0):Contact (model p):=by
  have hs:Stays 1 false (model p) p:=⟨h,Access.from_join (.refl h.live)⟩
  rcases le_or_gt 0 (lo p) with he|he
  · exact direct hs hl he
  have hq:=h.sun.left
  have hr:0<1+p.q:=add_pos zero_lt_one hq
  have ht:p.A<goal p:=(lt_div_iff₀ hr).mpr (by unfold lo at he;linarith only [he])
  have hv:goal p<1:=(div_lt_one hr).mpr (by unfold Params.k;linarith only [hq])
  obtain ⟨g,hg⟩:=path h.sun (ht.trans hv) hl
  have hI {x:ℝ} (hx:x∈Icc p.A (goal p)):x∈I:=⟨h.sun.pos.trans_le hx.1,hx.2.trans_lt hv⟩
  have hw (x:ℝ):lo (g x)=(1+p.q)*(x-goal p):=by
    unfold lo goal Params.k;rw [hg.q,hg.atA];field_simp
  have hs':Stays 1 false (model p) (g p.A):=by rwa [hg.start]
  have endpt {x:ℝ} (hx:x∈Ioc p.A (goal p)) (hh:Before 1 false (model p) g p.A x):=
    hg.terminal h.sun hl (hI (Ioc_subset_Icc_self hx))
      ((hw x).trans_le (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hx.2))) hh hx.1
  rcases MotionEnds.either (t:=goal p) hs' (fun _ hx=>(hg.tracks _ (hI hx)).code) with hh|⟨x,hx,hh,hv⟩
  · rcases endpt ⟨ht,le_rfl⟩ hh with hr|hr
    · exact hr
    exact direct hr ((hg.angle _).trans_lt hl) (by rw [hw,sub_self,mul_zero])
  exact (endpt (Ioo_subset_Ioc_self hx) hh).resolve_right fun he=>hv he.1
theorem ordered_reduction
    (hw:∀f c,Drag f c→c.α=0→Balance.Home false f)
    (hs:∀f c m x,Hitch f c m x→Balance.Home false f):Ordered 1 false true:=by
  have hh {p:Params} (hp:Rig 1 false p) (hl:p.θ<0):Balance.Home false (model p):=by
    rcases reaches hp hl with ⟨c,hc,he⟩|⟨c,m,x,hc⟩
    · exact hw _ _ hc he
    exact hs _ _ _ _ hc
  exact fun _ _ hp hq ht hu=>(hh hp ht).same (hh hq hu)
end Course
end Chambers.Ascend.Dune
