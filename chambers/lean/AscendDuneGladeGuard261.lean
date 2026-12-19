import AscendDuneGladeHigh261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

def buffer (p:Params):=p.A*minimum p
def Guard (b:ℝ) (p:Params):=∀y∈Ico (-1:ℝ) 0,b*buffer p≤p.R y
def Free (b:ℝ) (p:Params):=∀y∈Ico (-1:ℝ) 0,b*buffer p<p.R y
def bank (p:Params) (b y:ℝ):=(p.A-y)*(total p*y^2-Stream.Rill.Pi p y)+(p.R p.A-b*buffer p)*y^2
theorem net_force (h:Sun p) (hy:y≠0):p.R y=p.A*Gap p-y*total p-(p.A-y)*Φ p y:=by
  have ha:=h.pos
  rw [Stream.force h hy];unfold Gap total;field_simp;ring
theorem bank_pos (h:Sun p):0<bank p b 0:=by
  have ha:=h.pos
  have hq:=h.left
  unfold bank Stream.Rill.Pi Stream.Rill.L Params.t
  simp;positivity
theorem bank_val (h:Sun p) (hy:y≠0):bank p b y=(p.R y-b*buffer p)*y^2:=by
  rw [bank,Stream.Rill.Pi_value hy,Stream.Rill.force' h hy]
  unfold Stream.Rill.H;ring
theorem buffer_pos (h:Sun p) (ht:p.θ<0):0<buffer p:=by
  have ha:=h.pos
  have hq:=h.left
  have hk:=h.k_pos
  have hh:=neg_pos.mpr ht
  unfold buffer minimum;positivity
theorem Guard.below (h:Guard b p) (hb:0<b) (w:Sun p) (ht:p.θ<0):Fence.Two.Below p:=
  fun _ hy=>(mul_pos hb (buffer_pos w ht)).trans_le (h _ hy)
theorem Free.guard (h:Free b p):Guard b p:=fun _ hy=>(h _ hy).le
theorem bank_reg {u:Shelf.Site} (h:Sun (param u)) (b y:ℝ):
    ContinuousAt (fun z:(ℝ×Shelf.Site)×ℝ=>bank (param z.1.2) z.1.1 z.2) ((b,u),y):=by
  have ha:0<u.2.1:=h.pos
  have hq:0<u.1.1:=h.left
  have hk:0<1-u.1.1:=h.k_pos
  simp only [bank,buffer,minimum,Stream.Rill.Pi,Stream.Rill.L,total,Params.α,Params.β,Params.R,
    Params.xNull_eq,Params.θ,Params.k,Shelf.form,Params.t]
  fun_prop (disch:=positivity)
theorem bank_near {u:Shelf.Site} (h:Sun (param u)) (hh:Free b (param u)):
    ∀ᶠv in 𝓝 (b,u), Sun (param v.2)→Free v.1 (param v.2):=by
  have hk:∀ᶠv in 𝓝 (b,u),∀y∈Icc (-1:ℝ) 0,0<bank (param v.2) v.1 y:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have he:0<bank (param u) b y:=by
      rcases hy.2.lt_or_eq with hr|rfl
      · rw [bank_val h hr.ne];exact mul_pos (sub_pos.mpr (hh _ ⟨hy.1,hr⟩)) (sq_pos_of_neg hr)
      exact bank_pos h
    exact (bank_reg h b y).eventually_mem (Ioi_mem_nhds he)
  filter_upwards [hk] with v hv hG y hy
  have hr:=hv y (Ico_subset_Icc_self hy)
  rw [bank_val hG hy.2.ne] at hr
  exact sub_pos.mp (pos_of_mul_pos_left hr (sq_nonneg _))
theorem Free.near (hh:Free b p) (h:Sun p):
    ∀ᶠu in 𝓝 (codeP p),Sun (param u)→Free b (param u):=by
  have hi:ContinuousAt (fun z:Shelf.Site=>(b,z)) (codeP p):=by fun_prop
  exact hi.eventually (bank_near (by simpa using h) (by simpa using hh))
theorem chooses (h:Sun p) (hb:Fence.Two.Below p):∃b∈Ioo (0:ℝ) 1,Free b p:=by
  have ht:Sun (param (codeP p)):=by simpa
  have hg:Free 0 (param (codeP p)):=by simpa [Free,Fence.Two.Below] using hb
  have hr:ContinuousAt (fun z:ℝ=>(z,codeP p)) 0:=by fun_prop
  obtain ⟨b,hg,hb⟩:=(((hr.eventually (bank_near ht hg)).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨b,hb,by simpa using hg ht⟩

end Glade

end Chambers.Ascend.Dune
