import HingePierTune261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit LeastSide)
variable {x y r:ℝ}
open Offset (Raw)
variable {a w:Raw}

def Pinch (f:Coeff) (m z:Plane):Prop:=Post f m z ∧ read f m z∈Ore.Bad ∧ Pair (raw (read f m z)) 0
theorem local_pinch (hp:p∈Ore.Bad) (hh:Pair (raw p) 0) (h:View p f m z):Pinch f m z:=by
  exact ⟨h.post hp.1.1,by rw [h.eq hp.1.1];exact hp,by rw [h.eq hp.1.1];exact hh⟩
theorem Pinch.lost (h:Pinch f m z):Lost f m z:=⟨h.1,subset_closure h.2.1⟩
theorem Pinch.advance (h:Pinch f m z) (hs:0<s) (ha:Pushes M u (s • f) g) (hd:0<determinant M):
    Pinch g (act M m+u) (act M z+u):=local_pinch h.2.1 h.2.2 (h.1.view.advance hs ha hd)
theorem Pinch.credit (h:Pinch f m z):Credit f m 3 1:=by
  let p:=read f m z
  have hl:Land (raw p):=h.1.city
  have hh:Credit (raw p) 0 3 1:=store ⟨hl.room,hl.axis.1,hl.axis.2.2⟩ h.2.2
  obtain ⟨M,s,hd,hs,ha,hz⟩:=h.1.view
  have hu:=((hh.scale hs.ne').push ha).clean (inv_pos.mpr hs)
  simpa only [act_zero,zero_add] using hu
theorem Pinch.reg (h:Pinch f m z):∀ᶠw:Input in 𝓝 (f,m,z),Post w.1 w.2.1 w.2.2→Pinch w.1 w.2.1 w.2.2:=by
  have hh:=h.1.cont
  filter_upwards [hh.eventually (Ore.open_bad.mem_nhds h.2.1),
    (Ore.raw_cont.continuousAt.comp hh).eventually (h.2.2.near (Ore.pinned ..).1)] with u hu hv hw
  exact ⟨hw,hu,hv⟩
theorem Yard.post (h:Yard f m) (ht:tr f m=0) (hz:Hot f z):Post f m z:=
  ⟨h.1,ht,fun v hv=>pos_of_mul_pos_right ((Wheel.Wash.focus h.2.1).sign hv) h.2.2.le,hz⟩
theorem Pinch.strict (hp:Pinch a.make m z) (ho:Order a):∃b:Raw,Strict b ∧ ∃m z,Pinch b.make m z:=by
  have ha:=proper ho hp.1 hp.credit
  have he:0<m.2:=by simpa [jac,Raw.make] using hp.1.yard.2.2
  obtain ⟨A,hA,hB⟩:=companion hp.1.hot
  have hv:=edits_near hp.1
  have hu:=hv.fst_nhds.prodMk_nhds (hv.snd_nhds.prodMk_nhds (hA.comp hv.fst_nhds))
  obtain ⟨t,hr,hy,hg,hp'⟩:=((ha.move he).and ((hv.eventually hp.1.yard.near).and
    ((hv.fst_nhds.eventually hB).and (hu.eventually hp.reg)))).exists
  obtain ⟨hz,ht⟩:=edited a m t
  exact ⟨edits a m t,hr,_,_,hp' ((hy hz).post ht hg)⟩
theorem uniform (hp:p∈Ore.Bad) (hh:Pair (raw p) 0):∃b:Raw,Strict b ∧ ∃m z,Pinch b.make m z:=by
  obtain ⟨a,⟨M,u,ha,hd⟩,ho⟩:=least hp.1.1.low
  have he:Pushes M u ((1:ℝ) • raw p) a.make:=by rw [one_smul];exact ha
  exact ((local_pinch hp hh (sober p)).advance zero_lt_one he hd).strict ho

end Pier

end Chambers.Hinge
