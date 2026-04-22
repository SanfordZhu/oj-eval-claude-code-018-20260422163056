/**
 * @file parser.cpp
 * @brief Parsing implementation for Scheme syntax tree to expression tree conversion
 * 
 * This file implements the parsing logic that converts syntax trees into
 * expression trees that can be evaluated.
 * primitive operations, and function applications.
 */

#include "RE.hpp"
#include "Def.hpp"
#include "syntax.hpp"
#include "value.hpp"
#include "expr.hpp"
#include <map>
#include <string>
#include <iostream>

#define mp make_pair
using std::string;
using std::vector;
using std::pair;

extern std::map<std::string, ExprType> primitives;
extern std::map<std::string, ExprType> reserved_words;

Expr Syntax::parse(Assoc &env) {
    throw RuntimeError("Unimplemented parse method");
}

Expr Number::parse(Assoc &env) {
    return Expr(new Fixnum(n));
}

Expr RationalSyntax::parse(Assoc &env) {
    return Expr(new RationalNum(numerator, denominator));
}

Expr SymbolSyntax::parse(Assoc &env) {
    return Expr(new Var(s));
}

Expr StringSyntax::parse(Assoc &env) {
    return Expr(new StringExpr(s));
}

Expr TrueSyntax::parse(Assoc &env) {
    return Expr(new True());
}

Expr FalseSyntax::parse(Assoc &env) {
    return Expr(new False());
}

static vector<Expr> parseParams(const vector<Syntax> &stxs, size_t start, Assoc &env) {
    vector<Expr> ps;
    for (size_t i = start; i < stxs.size(); ++i) ps.push_back(stxs[i]->parse(env));
    return ps;
}

Expr List::parse(Assoc &env) {
    if (stxs.empty()) {
        return Expr(new Quote(Syntax(new List())));
    }

    SymbolSyntax *id = dynamic_cast<SymbolSyntax*>(stxs[0].get());
    if (id == nullptr) {
        Expr rator = stxs[0]->parse(env);
        vector<Expr> args = parseParams(stxs, 1, env);
        return Expr(new Apply(rator, args));
    } else {
        string op = id->s;
        if (reserved_words.count(op) != 0) {
            switch (reserved_words[op]) {
                case E_BEGIN: {
                    vector<Expr> es = parseParams(stxs, 1, env);
                    return Expr(new Begin(es));
                }
                case E_QUOTE: {
                    if (stxs.size() != 2) throw RuntimeError("Wrong number of arguments for quote");
                    return Expr(new Quote(stxs[1]));
                }
                case E_IF: {
                    if (stxs.size() != 4) throw RuntimeError("Wrong number of arguments for if");
                    Expr c = stxs[1]->parse(env);
                    Expr t = stxs[2]->parse(env);
                    Expr e = stxs[3]->parse(env);
                    return Expr(new If(c, t, e));
                }
                case E_COND: {
                    vector<vector<Expr>> clauses;
                    for (size_t i = 1; i < stxs.size(); ++i) {
                        List* lst = dynamic_cast<List*>(stxs[i].get());
                        if (!lst) throw RuntimeError("cond clause must be list");
                        vector<Expr> clause;
                        for (auto &sx : lst->stxs) clause.push_back(sx->parse(env));
                        clauses.push_back(clause);
                    }
                    return Expr(new Cond(clauses));
                }
                case E_LAMBDA: {
                    if (stxs.size() < 3) throw RuntimeError("lambda requires parameters and body");
                    List* paramsList = dynamic_cast<List*>(stxs[1].get());
                    if (!paramsList) throw RuntimeError("lambda parameters must be list");
                    vector<string> params;
                    for (auto &sx : paramsList->stxs) {
                        SymbolSyntax* sym = dynamic_cast<SymbolSyntax*>(sx.get());
                        if (!sym) throw RuntimeError("parameter must be symbol");
                        params.push_back(sym->s);
                    }
                    vector<Expr> bodies = parseParams(stxs, 2, env);
                    Expr body = bodies.size() == 1 ? bodies[0] : Expr(new Begin(bodies));
                    return Expr(new Lambda(params, body));
                }
                case E_DEFINE: {
                    if (stxs.size() < 3) throw RuntimeError("define requires name and value");
                    // (define (fname args...) body...)
                    if (auto fnList = dynamic_cast<List*>(stxs[1].get())) {
                        if (fnList->stxs.empty()) throw RuntimeError("invalid define");
                        SymbolSyntax* nameSym = dynamic_cast<SymbolSyntax*>(fnList->stxs[0].get());
                        if (!nameSym) throw RuntimeError("function name must be symbol");
                        vector<string> params;
                        for (size_t i = 1; i < fnList->stxs.size(); ++i) {
                            SymbolSyntax* ps = dynamic_cast<SymbolSyntax*>(fnList->stxs[i].get());
                            if (!ps) throw RuntimeError("parameter must be symbol");
                            params.push_back(ps->s);
                        }
                        vector<Expr> bodies = parseParams(stxs, 2, env);
                        Expr body = bodies.size() == 1 ? bodies[0] : Expr(new Begin(bodies));
                        Expr lam = Expr(new Lambda(params, body));
                        return Expr(new Define(nameSym->s, lam));
                    } else {
                        SymbolSyntax* nameSym = dynamic_cast<SymbolSyntax*>(stxs[1].get());
                        if (!nameSym) throw RuntimeError("define name must be symbol");
                        vector<Expr> bodies = parseParams(stxs, 2, env);
                        Expr body = bodies.size() == 1 ? bodies[0] : Expr(new Begin(bodies));
                        return Expr(new Define(nameSym->s, body));
                    }
                }
                case E_LET: {
                    if (stxs.size() < 3) throw RuntimeError("let requires bindings and body");
                    List* bindList = dynamic_cast<List*>(stxs[1].get());
                    if (!bindList) throw RuntimeError("let bindings must be list");
                    vector<pair<string, Expr>> binds;
                    for (auto &b : bindList->stxs) {
                        List* pairList = dynamic_cast<List*>(b.get());
                        if (!pairList || pairList->stxs.size() != 2) throw RuntimeError("each binding must be (name value)");
                        SymbolSyntax* nameSym = dynamic_cast<SymbolSyntax*>(pairList->stxs[0].get());
                        if (!nameSym) throw RuntimeError("binding name must be symbol");
                        binds.push_back(mp(nameSym->s, pairList->stxs[1]->parse(env)));
                    }
                    vector<Expr> bodies = parseParams(stxs, 2, env);
                    Expr body = bodies.size() == 1 ? bodies[0] : Expr(new Begin(bodies));
                    return Expr(new Let(binds, body));
                }
                case E_LETREC: {
                    if (stxs.size() < 3) throw RuntimeError("letrec requires bindings and body");
                    List* bindList = dynamic_cast<List*>(stxs[1].get());
                    if (!bindList) throw RuntimeError("letrec bindings must be list");
                    vector<pair<string, Expr>> binds;
                    for (auto &b : bindList->stxs) {
                        List* pairList = dynamic_cast<List*>(b.get());
                        if (!pairList || pairList->stxs.size() != 2) throw RuntimeError("each binding must be (name value)");
                        SymbolSyntax* nameSym = dynamic_cast<SymbolSyntax*>(pairList->stxs[0].get());
                        if (!nameSym) throw RuntimeError("binding name must be symbol");
                        binds.push_back(mp(nameSym->s, pairList->stxs[1]->parse(env)));
                    }
                    vector<Expr> bodies = parseParams(stxs, 2, env);
                    Expr body = bodies.size() == 1 ? bodies[0] : Expr(new Begin(bodies));
                    return Expr(new Letrec(binds, body));
                }
                case E_SET: {
                    if (stxs.size() != 3) throw RuntimeError("set! requires variable and value");
                    SymbolSyntax* nameSym = dynamic_cast<SymbolSyntax*>(stxs[1].get());
                    if (!nameSym) throw RuntimeError("set! target must be symbol");
                    return Expr(new Set(nameSym->s, stxs[2]->parse(env)));
                }
                default:
                    throw RuntimeError("Unknown reserved word: " + op);
            }
        }

        if (find(op, env).get() != nullptr) {
            vector<Expr> args = parseParams(stxs, 1, env);
            return Expr(new Apply(Expr(new Var(op)), args));
        }
        if (primitives.count(op) != 0) {
            vector<Expr> parameters = parseParams(stxs, 1, env);
            ExprType op_type = primitives[op];
            switch (op_type) {
                case E_PLUS: {
                    if (parameters.size() == 2) return Expr(new Plus(parameters[0], parameters[1]));
                    return Expr(new PlusVar(parameters));
                }
                case E_MINUS: {
                    if (parameters.size() == 2) return Expr(new Minus(parameters[0], parameters[1]));
                    return Expr(new MinusVar(parameters));
                }
                case E_MUL: {
                    if (parameters.size() == 2) return Expr(new Mult(parameters[0], parameters[1]));
                    return Expr(new MultVar(parameters));
                }
                case E_DIV: {
                    if (parameters.size() == 2) return Expr(new Div(parameters[0], parameters[1]));
                    return Expr(new DivVar(parameters));
                }
                case E_MODULO: {
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for modulo");
                    return Expr(new Modulo(parameters[0], parameters[1]));
                }
                case E_LIST: {
                    return Expr(new ListFunc(parameters));
                }
                case E_CONS: {
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for cons");
                    return Expr(new Cons(parameters[0], parameters[1]));
                }
                case E_CAR: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for car");
                    return Expr(new Car(parameters[0]));
                }
                case E_CDR: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for cdr");
                    return Expr(new Cdr(parameters[0]));
                }
                case E_SETCAR: {
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for set-car!");
                    return Expr(new SetCar(parameters[0], parameters[1]));
                }
                case E_SETCDR: {
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for set-cdr!");
                    return Expr(new SetCdr(parameters[0], parameters[1]));
                }
                case E_LT: {
                    if (parameters.size() == 2) return Expr(new Less(parameters[0], parameters[1]));
                    return Expr(new LessVar(parameters));
                }
                case E_LE: {
                    if (parameters.size() == 2) return Expr(new LessEq(parameters[0], parameters[1]));
                    return Expr(new LessEqVar(parameters));
                }
                case E_EQ: {
                    if (parameters.size() == 2) return Expr(new Equal(parameters[0], parameters[1]));
                    return Expr(new EqualVar(parameters));
                }
                case E_GE: {
                    if (parameters.size() == 2) return Expr(new GreaterEq(parameters[0], parameters[1]));
                    return Expr(new GreaterEqVar(parameters));
                }
                case E_GT: {
                    if (parameters.size() == 2) return Expr(new Greater(parameters[0], parameters[1]));
                    return Expr(new GreaterVar(parameters));
                }
                case E_AND: {
                    return Expr(new AndVar(parameters));
                }
                case E_OR: {
                    return Expr(new OrVar(parameters));
                }
                case E_NOT: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for not");
                    return Expr(new Not(parameters[0]));
                }
                case E_EQQ: {
                    if (parameters.size() != 2) throw RuntimeError("Wrong number of arguments for eq?");
                    return Expr(new IsEq(parameters[0], parameters[1]));
                }
                case E_BOOLQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for boolean?");
                    return Expr(new IsBoolean(parameters[0]));
                }
                case E_INTQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for number?");
                    return Expr(new IsFixnum(parameters[0]));
                }
                case E_NULLQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for null?");
                    return Expr(new IsNull(parameters[0]));
                }
                case E_PAIRQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for pair?");
                    return Expr(new IsPair(parameters[0]));
                }
                case E_PROCQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for procedure?");
                    return Expr(new IsProcedure(parameters[0]));
                }
                case E_SYMBOLQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for symbol?");
                    return Expr(new IsSymbol(parameters[0]));
                }
                case E_LISTQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for list?");
                    return Expr(new IsList(parameters[0]));
                }
                case E_STRINGQ: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for string?");
                    return Expr(new IsString(parameters[0]));
                }
                case E_DISPLAY: {
                    if (parameters.size() != 1) throw RuntimeError("Wrong number of arguments for display");
                    return Expr(new Display(parameters[0]));
                }
                case E_VOID: {
                    if (!parameters.empty()) throw RuntimeError("void takes no arguments");
                    return Expr(new MakeVoid());
                }
                case E_EXIT: {
                    if (!parameters.empty()) throw RuntimeError("exit takes no arguments");
                    return Expr(new Exit());
                }
                default:
                    throw RuntimeError("unknown primitive");
            }
        }

        vector<Expr> args = parseParams(stxs, 1, env);
        return Expr(new Apply(Expr(new Var(op)), args));
    }
}
